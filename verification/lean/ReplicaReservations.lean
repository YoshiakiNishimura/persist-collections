import ReplicaTrustedOpen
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

-- A reservation can survive a crash that precedes the publication attempt.
inductive Reserved : List (Event × Nat) → List (Option Word) → Prop where
  | nil : Reserved [] []
  | orphan {rows slots} : Reserved rows slots → Reserved rows (none :: slots)
  | attempt {row slot rows slots} : Recorded row slot → Reserved rows slots →
      Reserved (row :: rows) (slot :: slots)

theorem padReceipts {rows slots} (reserved : Reserved rows slots)
    {n m} (run : Receipts n rows m) :
    ∃ padded, Receipts n padded m ∧ List.Forall₂ Recorded padded slots := by
  induction reserved generalizing n with
  | nil => exact ⟨[],run,.nil⟩
  | orphan _ ih =>
    obtain ⟨padded,chain,paired⟩ := ih run
    have stutter : receipt n (none,n) := by simp [receipt,replied]
    exact ⟨_,.cons stutter chain,.cons (.inl rfl) paired⟩
  | attempt recorded _ ih =>
    cases run with
    | cons step tail =>
      obtain ⟨padded,chain,paired⟩ := ih tail
      exact ⟨_,.cons step chain,.cons recorded paired⟩

theorem paddedCTL {s t : Damaged diff} {ops log bs} (run : UnifiedRun s ops log bs t)
    (start : Word) (exactStart : start.val = s.recovered.round.head.val)
    {stored} (slots : Reserved (log.map PublicStep.reply) stored) :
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
  obtain ⟨_,chain,paired⟩ := padReceipts slots ledger
  obtain ⟨final,replay,lo,hi⟩ := reservedBounds chain (bound _) (start,start)
    (le_of_eq exactStart) (le_of_eq exactStart.symm) paired
  refine ⟨?_,final,replay,lo,hi,(unifiedCTL run start.val (le_of_eq exactStart)).2.2.2,?_⟩
  · rw [exactStart]
    exact livePositive (cacheInvariant (crashInvariant s.recovered.history).2.1).1
  · intro front listing images other
    rw [fold]
    exact exactReadEq _ _ hi front listing images other

theorem mixedLoss (a b : Event × Nat) :
    Reserved [a,b] [none,none,none,none,receiptInput b] :=
  .orphan (.orphan (.attempt (.inl rfl) (.orphan (.attempt (.inr rfl) .nil))))

theorem noOrphanAck (g : Word) : ¬ Reserved [] [some g] := by
  intro h
  cases h

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
