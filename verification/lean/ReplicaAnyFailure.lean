import ReplicaChunkFailure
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

theorem shortCircuit {pre body trailer attempt base j d final five}
    (prior : DiskSequence pre body trailer attempt base freshStage j d)
    (index : j < (width five).val)
    (failed : slotAction pre body trailer (attempt j) (base+j) d = ok (false,final)) :
    replica.publish (diskPublisher pre body trailer attempt base (bootBarriers true))
      freshStage five = ok (.Rejected,final) := by
  have small : j < 5 := by cases five <;> simp [width] at index <;> omega
  rcases j with _|_|_|_|_|j
  · cases prior
    simp only [Nat.add_zero] at failed
    simp [replica.publish,diskPublisher,bootBarriers,failed]
  · cases prior with | write s1 e0 =>
      cases s1
      simp only [Nat.zero_add,Nat.add_zero] at failed e0
      simp [replica.publish,diskPublisher,bootBarriers,failed,e0]
  · cases prior with | write s1 e1 =>
      cases s1 with | write s2 e0 =>
        cases s2
        simp only [Nat.zero_add,Nat.add_zero] at failed e0 e1
        simp [replica.publish,diskPublisher,bootBarriers,failed,e0,e1]
  · have onlyFive : five = true := by cases five <;> simp_all [width]
    subst five
    cases prior with | write s1 e2 =>
      cases s1 with | write s2 e1 =>
        cases s2 with | write s3 e0 =>
          cases s3
          simp only [Nat.zero_add,Nat.add_zero] at failed e0 e1 e2
          simp [replica.publish,diskPublisher,bootBarriers,failed,e0,e1,e2]
  · have onlyFive : five = true := by cases five <;> simp_all [width]
    subst five
    cases prior with | write s1 e3 =>
      cases s1 with | write s2 e2 =>
        cases s2 with | write s3 e1 =>
          cases s3 with | write s4 e0 =>
            cases s4
            simp only [Nat.zero_add,Nat.add_zero] at failed e0 e1 e2 e3
            simp [replica.publish,diskPublisher,bootBarriers,failed,e0,e1,e2,e3]
  · omega

theorem stoppedRun {pre body trailer : Buffer} (attempt : Nat → Attempt)
    {base j : Nat} {five : Bool} (index : j < (width five).val)
    (success : ∀ i, i < j → completed (attempt i) pre body trailer = true)
    {bytes} (stop : StopsAt pre body trailer (attempt j) bytes) :
    ∃ d, DiskSequence pre body trailer attempt base freshStage j d ∧
      replica.publish (diskPublisher pre body trailer attempt base (bootBarriers true))
        freshStage five = ok (.Rejected,Function.update d (base+j) (some bytes)) := by
  obtain ⟨d,prior⟩ := constructSequence pre body trailer attempt base j success
  have free := (sequenceStore prior).2.2 j le_rfl
  change d (base+j) = none at free
  refine ⟨d,prior,shortCircuit prior index ?_⟩
  rw [runAction,ite_eq_left free,stop.2.1,nextDisk,ite_eq_left stop.1,stop.2.2]

theorem sequenceOutside {pre body trailer attempt base start j d}
    (prior : DiskSequence pre body trailer attempt base start j d) (k : Nat)
    (outside : k < base ∨ base+j ≤ k) : d k = start k := by
  induction prior with
  | empty => rfl
  | @write n before after seq step ih =>
    rw [runAction] at step
    split at step
    · rw [Result.ok.injEq,Prod.mk.injEq] at step
      rw [← step.2,nextDisk]
      split
      · rw [Function.update_of_ne (by omega)]
        exact ih (by omega)
      · exact ih (by omega)
    · simp at step

theorem stoppedRestart {pre body trailer : Buffer} (attempt : Nat → Attempt)
    (base : Nat) {j : Nat} {five : Bool} (index : j < (width five).val)
    (success : ∀ i, i < j → completed (attempt i) pre body trailer = true)
    {bytes} (stop : StopsAt pre body trailer (attempt j) bytes) (kind : UnitKind) :
    ∃ disk, replica.publish (diskPublisher pre body trailer attempt base (bootBarriers true))
        freshStage five = ok (.Rejected,disk) ∧ disk (base+j) = some bytes ∧
      (∀ k, k < base ∨ base+j < k → disk k = none) ∧
      ∃ saved, ∀ (ops : List LaterEdit) (binding : Option Nat → Option Nat),
        (∀ k, binding k ∈ jointHistory (saved,[none]) ops k) →
        ∀ (tails : List String) (es : List RawEntry),
          es.Perm (firstListing five kind (decide (binding none = some 0)) tails) →
          BootAbsent es := by
  obtain ⟨d,seq,run⟩ := stoppedRun (base := base) attempt index success stop
  refine ⟨_,run,Function.update_self _ _ _,?_,rejectedBoot run freshLife 0 kind⟩
  intro k outside
  rw [Function.update_of_ne (by omega)]
  exact sequenceOutside seq k (by omega)

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
