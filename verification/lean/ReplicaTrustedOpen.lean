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

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
