import ReplicaDiskHistory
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
theorem actualBarriers {pre body trailer attempt base other start five result final}
    (run : replica.publish (diskPublisher pre body trailer attempt base other) start five =
      ok (result,final)) :
    AttemptsFrom start final ∧ ∃ good, replica.publish (barriers other good) () five = ok (result,()) := by
  obtain ⟨b0,s0,e0⟩ := totalAction pre body trailer (attempt 0) (base+0) start
  obtain ⟨b1,s1,e1⟩ := totalAction pre body trailer (attempt 1) (base+1) s0
  obtain ⟨b2,s2,e2⟩ := totalAction pre body trailer (attempt 2) (base+2) s1
  obtain ⟨b3,s3,e3⟩ := totalAction pre body trailer (attempt 3) (base+3) s2
  obtain ⟨b4,s4,e4⟩ := totalAction pre body trailer (attempt 4) (base+4) s3
  rw [Nat.add_zero] at e0
  let good : Nat → Bool := fun i =>
    if i = 0 then b0 else if i = 1 then b1 else if i = 2 then b2 else if i = 3 then b3 else b4
  have a0 := AttemptsFrom.slot AttemptsFrom.start e0
  have a1 := AttemptsFrom.slot a0 e1
  have a2 := AttemptsFrom.slot a1 e2
  have a3 := AttemptsFrom.slot a2 e3
  have a4 := AttemptsFrom.slot a3 e4
  constructor
  · cases five <;> simp [replica.publish,diskPublisher,e0,e1,e2,e3,e4] at run
    all_goals split_ifs at run <;> simp at run <;> rw [← run.2] <;> first | assumption | exact .start
  refine ⟨good,?_⟩
  cases five <;> simp [replica.publish,diskPublisher,e0,e1,e2,e3,e4,barriers,good] at run ⊢
  all_goals split_ifs at run <;> simp at run <;> simp_all

theorem rejectedRecorder {other good five}
    (pub : replica.publish (barriers other good) () five = ok (.Rejected,()))
    (t : Lifetimes) (new : Nat) :
    ∃ saved, replica.publish (jointRecorder other good t new) (none,[none]) five =
      ok (.Rejected,saved,[none]) := by
  cases five <;> simp [replica.publish,barriers,jointRecorder] at pub ⊢
  all_goals split_ifs <;> simp_all

theorem rejectedDiskRetry {pre body trailer attempt base other start five final}
    (run : replica.publish (diskPublisher pre body trailer attempt base other) start five =
      ok (.Rejected,final)) (t : Lifetimes) (new : Nat) (kind : UnitKind) :
    AttemptsFrom start final ∧
    ∃ good saved, replica.publish (jointRecorder other good t new) (none,[none]) five =
        ok (.Rejected,saved,[none]) ∧
      ∀ (ops : List LaterEdit) (binding : Option Nat → Option Nat),
        (∀ k, binding k ∈ jointHistory (saved,[none]) ops k) →
        ∀ (tails : List String) (es : List RawEntry),
          es.Perm (firstListing five kind (decide (binding none = some new)) tails) →
          binding none = none ∧ createPermitted es = ok true ∧
          replica.try_newest decimalProducer ⟨es,none,∅⟩ = ok (.Ok none) := by
  obtain ⟨steps,good,plain⟩ := actualBarriers run
  obtain ⟨saved,replay⟩ := rejectedRecorder plain t new
  refine ⟨steps,good,saved,replay,?_⟩
  intro ops binding crash tails es order
  have absent : binding none = none := List.mem_singleton.mp (crash none)
  simp only [absent,reduceCtorEq,decide_false] at order
  exact ⟨absent,firstRetry five kind false tails order,firstScan five kind false tails order⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
