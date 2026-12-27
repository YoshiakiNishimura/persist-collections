import ReplicaWalkGap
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

-- Event tags only. The actual head is not an input to the fold.
def slackStep (n : Nat) (e : Event) : Nat :=
  if replied e then 0 else
    match e with
    | some (.Uncertain,some .SyncParent) => n + 1
    | _ => n

theorem slackReceipt {old row} (h : receipt old row) (last slack : Nat)
    (bound : old ≤ last + slack) :
    row.2 ≤ recordAck last row + slackStep slack row.1 := by
  cases ack : replied row.1 with
  | true => simp [recordAck,slackStep,ack]
  | false =>
    by_cases advanced : row.2 = old + 1
    · have uncertain := h.2.2.2 advanced ack
      simp [recordAck,slackStep,uncertain,replied,returnsError]; omega
    · have hi := h.2.1
      have lower : slack ≤ slackStep slack row.1 := by
        simp only [slackStep,ack,Bool.false_eq_true,ite_false]
        split <;> omega
      simp only [recordAck,ack,Bool.false_eq_true,ite_false]
      omega

theorem slackLedger {n xs m} (run : Receipts n xs m) (last slack : Nat)
    (bound : n ≤ last + slack) :
    m ≤ xs.foldl recordAck last + (xs.map Prod.fst).foldl slackStep slack := by
  induction run generalizing last slack with
  | nil => exact bound
  | cons step _ ih => exact ih _ _ (slackReceipt step last slack bound)

def remainingSlack (log : List PublicStep) (initial : Nat) :=
  (log.map PublicStep.event).foldl slackStep initial

theorem headBound {s t : Damaged diff} {ops log bs} (run : UnifiedRun s ops log bs t)
    (start : Word) (initial : Nat) (bound : s.recovered.round.head.val ≤ start.val + initial) :
    t.recovered.round.head.val ≤ savedFloor start log + remainingSlack log initial := by
  have h := slackLedger (unifiedInvariant run).2.1 _ _ bound
  simpa only [List.map_map,savedFloor,remainingSlack,Function.comp_def,PublicStep.reply] using h

theorem slackReset (before after : List PublicStep) (x : PublicStep)
    (ack : replied x.event = true) (initial : Nat) :
    remainingSlack (before ++ x :: after) initial = remainingSlack after 0 := by
  simp [remainingSlack,List.foldl_append,slackStep,ack]

theorem slackCTL {s t : Damaged diff} {ops log bs} (run : UnifiedRun s ops log bs t)
    (start : Word) (prior : start.val ≤ s.recovered.round.head.val)
    (initial : Nat) (bound : s.recovered.round.head.val ≤ start.val + initial) :
    savedFloor start log ≤ t.recovered.round.head.val ∧
    t.recovered.round.head.val ≤ savedFloor start log + remainingSlack log initial ∧
    AG (machine diff) (point t.recovered) (guarantee (machine diff) (version s.recovered)) := by
  obtain ⟨_,lo,_,ctl⟩ := unifiedCTL run start.val prior
  exact ⟨lo,headBound run start initial bound,ctl⟩

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
