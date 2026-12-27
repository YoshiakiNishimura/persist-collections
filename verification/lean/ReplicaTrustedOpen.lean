import ReplicaReceiptWindow
namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage
open Adaptive.TypedGraph
open ReplicationUnits (Edit Data literal header)
open Planner.Folding (source)
open scoped Classical
noncomputable section
open Adaptive.TypedGraph.AdaptiveReplication
open PersistCollections RepeatedRecoveryCTL RecoveryCTL.Mode
open MigrationCTL (Side engine)
open Replication (chosen bundle)
open ReplicaName ReplicaNamespace ReplicaAdapter ReplicaPipeline

open ReplicaDecimal
namespace HeldRoot

namespace Reopened
variable {diff : Bool}

open Planner (limit sat bound)

def plausible (w : Window) : Option Word → Prop
  | none => True
  | some g => w.1.val < g.val ∧ g.val ≤ (core.num.U64.saturating_add w.2 1#u64).val

open scoped Classical in
def checkedReplay : Window → List (Option Word) → Result (Option Window)
  | w,[] => ok (some w)
  | w,x::xs => if plausible w x then do
      let next ← replica.receipt_window w x
      checkedReplay next xs
    else ok none

theorem validReceipt {n row} (step : receipt n row) (fit : row.2 ≤ limit)
    (w : Window) (lo : w.1.val ≤ n) (hi : n ≤ w.2.val) :
    plausible w (receiptInput row) := by
  cases ack : replied row.1 with
  | false => simp [receiptInput,ack,plausible]
  | true =>
    have inc := step.2.2.1 ack
    simp [receiptInput,ack,plausible,ReplicaCost.cap,sat,min_eq_right fit]
    omega

theorem checkedReplayEq {n xs m} (run : Receipts n xs m) (fit : m ≤ limit)
    (w : Window) (lo : w.1.val ≤ n) (hi : n ≤ w.2.val) :
    checkedReplay w (xs.map receiptInput) =
      (do let result ← replayWindow w (xs.map receiptInput); ok (some result)) := by
  induction run generalizing w with
  | nil => simp [checkedReplay,replayWindow]
  | cons step tail ih =>
    have fits := le_trans (ledgerBounds tail _ le_rfl).2.2.1 fit
    obtain ⟨next,eq,_,low,high⟩ := windowStep step fits w lo hi
    simp [checkedReplay,replayWindow,validReceipt step fits w lo hi,eq,ih fit next low high]

def exactRead (m : Word) (front : List RawPull) (r : ImageReader) := do
  let scan ← strictScan front
  match scan with
  | .Ok (some g) =>
    if g.1.val > m.val then ok ([],none) else readSelected m (ok scan) r
  | _ => readSelected m (ok scan) r

theorem exactReadEq (w : World diff) (m : Word) (hi : w.round.head.val ≤ m.val)
    (front : List RawPull)
    (listing : (¬ ∃ x ∈ front, pullFault x) → ∃ rest, PartialListing w front rest)
    (slots : Nat → ReplicaVote.Slots) (other : ImageReader) :
    exactRead m front (atHead w slots other) =
      if (¬ ∃ x ∈ front, pullFault x) ∧ observedDir front (roundGen diff w.round) ∧
        m.val = w.round.head.val then
        ok ([roundGen diff w.round],some (raw w.round.bytes.val)) else ok ([],none) := by
  have normal := upperRead w m hi front listing slots other
  have total : ∃ a, strictScan front = ok a := by
    rw [strictCut front [],earlyScan,replica.try_newest,tryLoop]; exact ⟨_,rfl⟩
  obtain ⟨a,scan⟩ := total
  rw [scan] at normal
  unfold exactRead
  rcases a with (_|g)|code <;> simp [scan] at normal ⊢
  · exact normal
  · split
    · rename_i gt
      symm
      apply ite_eq_right
      rintro ⟨good,hit,_⟩
      obtain ⟨rest,valid⟩ := listing (by simpa using good)
      have eq := (walkHit _ _ _ valid (by simpa using good)).mpr hit
      rw [eq] at scan
      simp at scan
      subst g
      exact Nat.not_lt_of_ge hi gt
    · exact normal
  · exact normal

-- A reserved slot survives even if its acknowledgement did not.
def Recorded (row : Event × Nat) (stored : Option Word) :=
  stored = none ∨ stored = receiptInput row

theorem reservedBounds {n xs m} (run : Receipts n xs m) (fit : m ≤ limit)
    (w : Window) (lo : w.1.val ≤ n) (hi : n ≤ w.2.val)
    {stored} (slots : List.Forall₂ Recorded xs stored) :
    ∃ final, checkedReplay w stored = ok (some final) ∧ final.1.val ≤ m ∧ m ≤ final.2.val := by
  induction run generalizing w stored with
  | nil =>
    cases slots
    exact ⟨w,by simp [checkedReplay],lo,hi⟩
  | @cons n row xs m step tail ih =>
    cases slots with
    | cons h rest =>
      have fits := le_trans (ledgerBounds tail _ le_rfl).2.2.1 fit
      rcases h with rfl|rfl
      · rcases w with ⟨a,b⟩
        have low := le_trans lo step.1
        have high : row.2 ≤ (core.num.U64.saturating_add b 1#u64).val := by
          have inc := step.2.1
          simp only at hi
          simp [sat]; omega
        obtain ⟨final,eq,enclosed⟩ := ih fit (a,core.num.U64.saturating_add b 1#u64) low high rest
        exact ⟨final,by simp [checkedReplay,plausible,replica.receipt_window,lift,eq],enclosed⟩
      · obtain ⟨next,eq,_,low,high⟩ := windowStep step fits w lo hi
        obtain ⟨final,result,enclosed⟩ := ih fit next low high rest
        exact ⟨final,by simp [checkedReplay,validReceipt step fits w lo hi,eq,result],enclosed⟩

theorem reservedCTL {s t : Damaged diff} {ops log bs} (run : UnifiedRun s ops log bs t)
    (start : Word) (exactStart : start.val = s.recovered.round.head.val)
    {stored} (slots : List.Forall₂ Recorded (log.map PublicStep.reply) stored) :
    0 < start.val ∧ ∃ final, checkedReplay (start,start) stored = ok (some final) ∧
      final.1.val ≤ t.recovered.round.head.val ∧ t.recovered.round.head.val ≤ final.2.val ∧
      AG (machine diff) (point t.recovered) (guarantee (machine diff) (version s.recovered)) ∧
      ∀ front, ((¬ ∃ x ∈ front, pullFault x) → ∃ rest, PartialListing t.recovered front rest) →
      ∀ images other, exactRead final.2 front (atHead t.recovered images other) =
        if (¬ ∃ x ∈ front, pullFault x) ∧ observedDir front (roundGen diff t.recovered.round) ∧
          final.2.val = t.recovered.round.head.val then
          ok ([roundGen diff t.recovered.round],some (raw (log.foldl advanceRead (readState s)).2.val))
        else ok ([],none) := by
  obtain ⟨_,ledger,fold,_⟩ := unifiedInvariant run
  obtain ⟨final,replay,lo,hi⟩ := reservedBounds ledger (bound _) (start,start)
    (le_of_eq exactStart) (le_of_eq exactStart.symm) slots
  refine ⟨?_,final,replay,lo,hi,(unifiedCTL run start.val (le_of_eq exactStart)).2.2.2,?_⟩
  · rw [exactStart]
    exact livePositive (cacheInvariant (crashInvariant s.recovered.history).2.1).1
  · intro front listing images other
    rw [fold]
    exact exactReadEq _ _ hi front listing images other

inductive ReceiptLoss : List (Option Word) → List (Option Word) → Prop where
  | same (xs) : ReceiptLoss xs xs
  | crash {xs ys zs} : ReceiptLoss xs ys →
      List.Forall₂ (fun a b => b = none ∨ b = a) ys zs → ReceiptLoss xs zs

theorem retainReservations {rows xs ys} (slots : List.Forall₂ Recorded rows xs)
    (loss : ReceiptLoss xs ys) : List.Forall₂ Recorded rows ys := by
  induction loss with
  | same => exact slots
  | crash prev step ih =>
    have prior := ih
    clear ih slots prev
    induction step generalizing rows with
    | nil => cases prior; exact .nil
    | cons h _ tail =>
      cases prior with
      | cons recorded rest =>
        refine .cons ?_ (tail rest)
        rcases h with rfl|rfl
        · exact .inl rfl
        · exact recorded

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
