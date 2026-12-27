import ReplicaFirstPrefix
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
open MigrationCTL.Phase

theorem actionFresh {pre body trailer a k disk final}
    (step : slotAction pre body trailer a k disk = ok (true,final)) :
    disk k = none ∧ ∀ j, j ≠ k → final j = disk j := by
  rw [runAction] at step
  split at step
  next free =>
    rw [Result.ok.injEq,Prod.mk.injEq] at step
    refine ⟨free,?_⟩
    intro j ne
    rw [← step.2,nextDisk]
    split <;> simp [ne]
  next => simp at step

theorem sequenceFresh {pre body trailer attempt base start n disk}
    (seq : DiskSequence pre body trailer attempt base start n disk) :
    (∀ i, i < n → start (base+i) = none) ∧
    ∀ k, start k ≠ none → disk k = start k := by
  induction seq with
  | empty => simp
  | @write n prev final prior step ih =>
    obtain ⟨free,frame⟩ := actionFresh step
    have fresh : start (base+n) = none := by
      by_contra used
      exact used ((ih.2 _ used).symm.trans free)
    constructor
    · intro i lt
      by_cases last : i = n
      · exact last.symm ▸ fresh
      exact ih.1 i (by omega)
    · intro k used
      have ne : k ≠ base+n := by rintro rfl; contradiction
      exact (frame k ne).trans (ih.2 k used)

theorem failedSyncSlot {disk : DiskBytes} {k : Nat} (free : disk k = none)
    (a : Attempt) (created : a.create = true) (failed : a.sync = false)
    (pre body trailer : Buffer) :
    slotAction pre body trailer a k disk =
      ok (false,Function.update disk k (some (output a pre body trailer))) := by
  have no : completed a pre body trailer = false := by
    obtain ⟨_,_,flags⟩ := completedSpec a pre body trailer
    cases h : completed a pre body trailer with
    | false => rfl
    | true => rw [failed] at flags; simp [h] at flags
  rw [runAction,ite_eq_left free,nextDisk,ite_eq_left created,no]

theorem acceptedFresh {pre body trailer attempt base other start five r finish}
    (run : replica.publish (diskPublisher pre body trailer attempt base other)
      start five = ok (r,finish)) (accepted : r ≠ .Rejected) :
    (∀ i, i < (width five).val → start (base+i) = none) ∧
    ∀ k, start k ≠ none → finish k = start k :=
  sequenceFresh (publishSequence run accepted).1

theorem retryAfterFailedSync {disk : DiskBytes} {k : Nat} (free : disk k = none)
    (a : Attempt) (created : a.create = true) (failed : a.sync = false)
    (pre body trailer : Buffer) {left}
    (first : slotAction pre body trailer a k disk = ok (false,left))
    {p b t attempt base other five r finish}
    (retry : replica.publish (diskPublisher p b t attempt base other)
      left five = ok (r,finish)) (accepted : r ≠ .Rejected) :
    (∀ i, i < (width five).val → base+i ≠ k) ∧
    finish k = some (output a pre body trailer) := by
  rw [failedSyncSlot free a created failed,Result.ok.injEq,Prod.mk.injEq] at first
  have occupied : left k = some (output a pre body trailer) := by rw [← first.2,Function.update_self]
  obtain ⟨fresh,frame⟩ := acceptedFresh retry accepted
  refine ⟨?_,(frame k (by simp [occupied])).trans occupied⟩
  intro i lt eq
  have h := fresh i lt
  rw [eq,occupied] at h
  contradiction

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
