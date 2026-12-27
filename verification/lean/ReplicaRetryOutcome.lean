import ReplicaRetryTrace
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

def SameFree (d e : DiskBytes) := ∀ k, e k = none ↔ d k = none

theorem replaySlot {d e : DiskBytes} (eq : SameFree d e)
    {pre body trailer a k b final}
    (run : slotAction pre body trailer a k d = ok (b,final)) :
    ∃ next, slotAction pre body trailer a k e = ok (b,next) ∧ SameFree final next := by
  rw [runAction] at run ⊢
  simp only [eq k]
  split_ifs at run ⊢ <;> rw [Result.ok.injEq,Prod.mk.injEq] at run <;>
    obtain ⟨rfl,rfl⟩ := run <;> refine ⟨_,rfl,?_⟩
  · unfold nextDisk
    split
    · intro j
      by_cases same : j = k
      · simp [same]
      · simpa only [Function.update_of_ne same] using eq j
    · exact eq
  · exact eq

set_option maxHeartbeats 1400000 in
theorem replayDisk {pre body trailer attempt base other start five result final alt}
    (run : replica.publish (diskPublisher pre body trailer attempt base other) start five =
      ok (result,final)) (same : SameFree start alt) :
    ∃ next, replica.publish (diskPublisher pre body trailer attempt base other) alt five =
      ok (result,next) ∧ SameFree final next := by
  obtain ⟨b0,s0,e0⟩ := totalAction pre body trailer (attempt 0) (base+0) start
  obtain ⟨b1,s1,e1⟩ := totalAction pre body trailer (attempt 1) (base+1) s0
  obtain ⟨b2,s2,e2⟩ := totalAction pre body trailer (attempt 2) (base+2) s1
  obtain ⟨b3,s3,e3⟩ := totalAction pre body trailer (attempt 3) (base+3) s2
  obtain ⟨b4,s4,e4⟩ := totalAction pre body trailer (attempt 4) (base+4) s3
  rw [Nat.add_zero] at e0
  obtain ⟨_,f0,h0⟩ := replaySlot same e0
  obtain ⟨_,f1,h1⟩ := replaySlot h0 e1
  obtain ⟨_,f2,h2⟩ := replaySlot h1 e2
  obtain ⟨_,f3,h3⟩ := replaySlot h2 e3
  obtain ⟨_,f4,h4⟩ := replaySlot h3 e4
  cases five <;> simp [replica.publish,diskPublisher,e0,e1,e2,e3,e4,f0,f1,f2,f3,f4] at run ⊢
  all_goals split_ifs at run ⊢ <;> simp only [Result.ok.injEq,Prod.mk.injEq] at run <;>
    obtain ⟨rfl,rfl⟩ := run <;> exact ⟨_,rfl,by assumption⟩

theorem delayedPublication {cuts t d o p} (trace : RetryTrace cuts t d)
    (before : visibleObjects t o = d) (writes : CutWrites cuts o p)
    {pre body trailer attempt base other five result final}
    (run : replica.publish (diskPublisher pre body trailer attempt base other) d five =
      ok (result,final)) :
    ∃ next, replica.publish (diskPublisher pre body trailer attempt base other)
        (visibleObjects t p) five = ok (result,next) ∧ SameFree final next ∧
      (result = .Rejected →
        RetryTrace ((t,next)::(t,visibleObjects t p)::cuts) t next) := by
  obtain ⟨next,replay,eq⟩ := replayDisk run (interleavedDomain trace before writes)
  refine ⟨next,replay,eq,?_⟩
  intro rejected
  subst result
  exact .reject (interleaveCutWrites trace before writes) replay

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
