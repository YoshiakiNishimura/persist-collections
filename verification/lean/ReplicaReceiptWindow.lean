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

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
