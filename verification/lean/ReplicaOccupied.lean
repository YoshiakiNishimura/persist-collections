import ReplicaDiskSequence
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

def ExtendsDisk (s t : DiskBytes) := ∀ j, s j ≠ none → t j = s j

theorem extendSlot {pre body trailer a k disk done final}
    (step : slotAction pre body trailer a k disk = ok (done,final)) : ExtendsDisk disk final := by
  rw [runAction] at step
  intro j occupied
  split at step
  next free =>
    have apart : j ≠ k := fun eq => occupied (eq ▸ free)
    rw [Result.ok.injEq,Prod.mk.injEq] at step
    rw [← step.2,nextDisk]
    split <;> simp [apart]
  next =>
    rw [Result.ok.injEq,Prod.mk.injEq] at step
    rw [← step.2]

theorem ExtendsDisk.trans {a b c} (h : ExtendsDisk a b) (g : ExtendsDisk b c) :
    ExtendsDisk a c := by
  intro j occupied
  rw [g j (by rw [h j occupied]; exact occupied),h j occupied]

theorem stageRejected (pre body trailer : Buffer) (attempt : Nat → Attempt)
    (base : Nat) (other : replica.Barrier → Bool) (start : DiskBytes) (five : Bool)
    (failed : other .Stage = false) :
    replica.publish (diskPublisher pre body trailer attempt base other) start five =
      ok (.Rejected,start) := by
  simp [replica.publish,diskPublisher,failed]

theorem occupiedPublish (pre body trailer : Buffer) (attempt : Nat → Attempt)
    (base : Nat) (other : replica.Barrier → Bool) (start : DiskBytes) (five : Bool) :
    ∃ result final, replica.publish (diskPublisher pre body trailer attempt base other)
      start five = ok (result,final) ∧ ExtendsDisk start final := by
  obtain ⟨b0,s0,e0⟩ := totalAction pre body trailer (attempt 0) (base+0) start
  obtain ⟨b1,s1,e1⟩ := totalAction pre body trailer (attempt 1) (base+1) s0
  obtain ⟨b2,s2,e2⟩ := totalAction pre body trailer (attempt 2) (base+2) s1
  obtain ⟨b3,s3,e3⟩ := totalAction pre body trailer (attempt 3) (base+3) s2
  obtain ⟨b4,s4,e4⟩ := totalAction pre body trailer (attempt 4) (base+4) s3
  rw [Nat.add_zero] at e0
  have keep0 := extendSlot e0
  have keep1 := keep0.trans (extendSlot e1)
  have keep2 := keep1.trans (extendSlot e2)
  have keep3 := keep2.trans (extendSlot e3)
  have keep4 := keep3.trans (extendSlot e4)
  have refl : ExtendsDisk start start := fun _ _ => rfl
  simp [replica.publish,diskPublisher,e0,e1,e2,e3,e4]
  cases five <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
    split_ifs <;> simp only [Result.ok.injEq,Prod.mk.injEq] <;>
    exact ⟨_,_,⟨rfl,rfl⟩,by assumption⟩

theorem retainedFiles {pre body trailer attempt base other start five result final}
    (run : replica.publish (diskPublisher pre body trailer attempt base other)
      start five = ok (result,final)) :
    ∀ k, asItems start k ≠ none → asItems final k = asItems start k := by
  obtain ⟨_,_,exec,keep⟩ := occupiedPublish pre body trailer attempt base other start five
  rw [run,Result.ok.injEq,Prod.mk.injEq] at exec
  rw [exec.2]
  intro k present
  have occupied : start k ≠ none := by
    intro empty
    simp [asItems,empty] at present
  simp only [asItems,keep k occupied]

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
