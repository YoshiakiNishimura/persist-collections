import ReplicaRepairLedger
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

theorem repairUnique {s : Damaged diff} {a fits e f u v}
    (left : RepairObservation s a fits e u) (right : RepairObservation s a fits f v) :
    e = f ∧ u.generations = v.generations ∧ roundGen diff u.round = roundGen diff v.round := by
  suffices h : e = f ∧ u.generations = v.generations from ⟨h.1,h.2,sameHead h.2⟩
  unfold RepairObservation WorldObservation at left right
  cases alloc : cachedNext (roundGen diff s.recovered.round) false <;>
    rw [alloc] at left right
  · cases e <;> cases f <;> try contradiction
    exact ⟨rfl,by rw [left.2,right.2]⟩
  · cases e <;> cases f <;> try contradiction
    rename_i x y
    obtain ⟨r,t⟩ := x
    obtain ⟨z,k⟩ := y
    simp only at left right
    have eq := left.1.symm.trans right.1
    rw [Result.ok.injEq,Prod.mk.injEq,Prod.mk.injEq] at eq
    obtain ⟨rfl,_,rfl⟩ := eq
    exact ⟨rfl,left.2.2.1.trans right.2.2.1.symm⟩

theorem ledgerUnique {s : Damaged diff} {a fits e f u v}
    (left : RepairObservation s a fits e u) (right : RepairObservation s a fits f v)
    (last : Nat) :
    recordAck last (e,u.round.head.val) = recordAck last (f,v.round.head.val) := by
  obtain ⟨rfl,_,gen⟩ := repairUnique left right
  have head : u.round.head = v.round.head := congrArg Prod.fst gen
  rw [head]

-- Public metadata identifies a safe restart witness, not arbitrary file contents.
theorem recoverReply {s : Damaged diff} {a fits e u}
    (obs : RepairObservation s a fits e u) :
    ∃ v, RepairObservation s a fits e v ∧ v.generations = u.generations ∧
      roundGen diff v.round = roundGen diff u.round ∧
      readsImage v s.origin.world.round.bytes ∧ MonotoneRead s.recovered v ∧
      AG (machine diff) (point v) (guarantee (machine diff) (version s.recovered)) := by
  obtain ⟨f,v,other,reading,mon,ctl⟩ := damagedRepair s a
  obtain ⟨rfl,listing,gen⟩ := repairUnique other obs
  exact ⟨v,other,listing,gen,reading,mon,ctl⟩

def confirmedHeads (xs : List (Event × Nat)) :=
  (xs.filter (fun row => replied row.1)).map Prod.snd

theorem ledgerFromReplies {xs ys : List (Event × Nat)} (last : Nat)
    (same : confirmedHeads xs = confirmedHeads ys) :
    xs.foldl recordAck last = ys.foldl recordAck last := by
  rw [exactLedger,exactLedger]
  unfold confirmedHeads at same
  have eq := congrArg List.getLast? same
  simp only [List.getLast?_map] at eq
  rw [eq]

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
