import ReplicaFloorSlack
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
abbrev Window := Word × Word

def receiptInput (row : Event × Nat) : Option Word :=
  if replied row.1 then some (ReplicaCost.cap row.2) else none

def replayWindow : Window → List (Option Word) → Result Window
  | w,[] => ok w
  | w,x::xs => do
    let next ← replica.receipt_window w x
    replayWindow next xs

theorem windowStep {n row} (step : receipt n row) (fit : row.2 ≤ limit)
    (w : Window) (lo : w.1.val ≤ n) (hi : n ≤ w.2.val) :
    ∃ next, replica.receipt_window w (receiptInput row) = ok next ∧
      next.1.val = recordAck w.1.val row ∧ next.1.val ≤ row.2 ∧ row.2 ≤ next.2.val := by
  rcases w with ⟨a,b⟩
  simp only at lo hi
  cases ack : replied row.1 with
  | true =>
    refine ⟨(ReplicaCost.cap row.2,ReplicaCost.cap row.2),?_,?_⟩
    · simp [receiptInput,ack,replica.receipt_window]
    · simp [recordAck,ack,ReplicaCost.cap,min_eq_right fit]
  | false =>
    refine ⟨(a,core.num.U64.saturating_add b 1#u64),?_,?_⟩
    · simp [receiptInput,ack,replica.receipt_window,lift]
    · have lower := step.1
      have upper := step.2.1
      simp [recordAck,ack,sat]
      omega

theorem replayBounds {n xs m} (run : Receipts n xs m) (fit : m ≤ limit)
    (w : Window) (lo : w.1.val ≤ n) (hi : n ≤ w.2.val) :
    ∃ final, replayWindow w (xs.map receiptInput) = ok final ∧
      final.1.val = xs.foldl recordAck w.1.val ∧ final.1.val ≤ m ∧ m ≤ final.2.val := by
  induction run generalizing w with
  | nil => exact ⟨w,rfl,rfl,lo,hi⟩
  | cons step tail ih =>
    have fits := le_trans (ledgerBounds tail _ le_rfl).2.2.1 fit
    obtain ⟨next,eq,floor,low,high⟩ := windowStep step fits w lo hi
    obtain ⟨final,result,ack,enclosed⟩ := ih fit next low high
    refine ⟨final,?_,?_,enclosed⟩
    · simp [replayWindow,eq,result]
    · rw [ack,floor,List.foldl_cons]

theorem upperRead (w : World diff) (m : Word) (hi : w.round.head.val ≤ m.val)
    (front : List RawPull)
    (listing : (¬ ∃ x ∈ front, pullFault x) → ∃ rest, PartialListing w front rest)
    (slots : Nat → ReplicaVote.Slots) (other : ImageReader) :
    readSelected m (strictScan front) (atHead w slots other) =
      if (¬ ∃ x ∈ front, pullFault x) ∧ observedDir front (roundGen diff w.round) ∧
        m.val = w.round.head.val then
        ok ([roundGen diff w.round],some (raw w.round.bytes.val)) else ok ([],none) := by
  by_cases bad : ∃ x ∈ front, pullFault x
  · rw [strictFailure _ ((rawFaults _).mpr bad)]; simp [bad]
  obtain ⟨rest,valid⟩ := listing bad
  have positive := livePositive (cacheInvariant (crashInvariant w.history).2.1).1
  have pos : 0 < m.val := lt_of_lt_of_le positive hi
  by_cases hit : observedDir front (roundGen diff w.round)
  · have pick := (walkHit _ _ _ valid bad).mpr hit
    by_cases tight : m.val = w.round.head.val
    · rw [ite_eq_left ⟨bad,hit,tight⟩,pickedRead pick pos (le_of_eq tight)]
      have read := (imageOf w).2 slots
      simp [atHead,roundGen,read]
    · rw [pick,ite_eq_right (fun h => tight h.2.2)]
      exact noReadStale _ _ _ (Nat.lt_of_le_of_ne hi (Ne.symm tight))
  · rw [ite_eq_right (fun h => hit h.2.1)]
    rcases walkSelection _ _ _ valid bad m pos (atHead w slots other) with stop|seen|⟨g,_,lo,lt⟩
    · exact stop
    · contradiction
    · omega

theorem intervalCTL {s t : Damaged diff} {ops log bs} (run : UnifiedRun s ops log bs t)
    (start : Word) (prior : start.val ≤ s.recovered.round.head.val) :
    ∃ final, replayWindow (start,ReplicaCost.cap limit) ((log.map PublicStep.reply).map receiptInput) =
        ok final ∧ final.1.val = savedFloor start log ∧ final.1.val ≤ final.2.val ∧
      AG (machine diff) (point t.recovered) (guarantee (machine diff) (version s.recovered)) ∧
      ∀ front, ((¬ ∃ x ∈ front, pullFault x) → ∃ rest, PartialListing t.recovered front rest) →
      ∀ slots other, readSelected final.2 (strictScan front) (atHead t.recovered slots other) =
        if (¬ ∃ x ∈ front, pullFault x) ∧ observedDir front (roundGen diff t.recovered.round) ∧
          final.2.val = t.recovered.round.head.val then
          ok ([roundGen diff t.recovered.round],some (raw (log.foldl advanceRead (readState s)).2.val))
        else ok ([],none) := by
  obtain ⟨_,ledger,fold,_⟩ := unifiedInvariant run
  obtain ⟨final,replay,eq,lo,hi⟩ := replayBounds ledger (bound _)
    (start,ReplicaCost.cap limit) prior (by simpa [ReplicaCost.cap] using bound s.recovered.round.head)
  refine ⟨final,replay,eq,le_trans lo hi,(unifiedCTL run start.val prior).2.2.2,?_⟩
  intro front listing slots other
  rw [fold]
  exact upperRead _ _ hi front listing slots other

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
