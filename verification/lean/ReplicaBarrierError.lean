import ReplicaCacheBarrier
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

abbrev CallbackState := CacheState × Option replica.Barrier

def fileCallbacks (x : Gen) (other : replica.Barrier → Bool) (good : Nat → Bool) :
    replica.Publication CallbackState where
  run s op := do
    let (pass,next) ← (cacheBarriers x other good).run s.1 op
    ok (pass,next,if pass then s.2 else some op)

def tagOutcome : Option replica.Barrier → replica.Outcome
  | none | some .Retire => .Published
  | some .SyncParent => .Uncertain
  | _ => .Rejected

def returnsError (r : replica.Outcome) (tag : Option replica.Barrier) :=
  match r with
  | .Published => none
  | _ => tag

theorem callbackSpec {g x : Gen} {other good five r s tag}
    (run : replica.publish (fileCallbacks x other good) ((g,false),none) five = ok (r,s,tag)) :
    replica.publish (cacheBarriers x other good) (g,false) five = ok (r,s) ∧
    tagOutcome tag = r := by
  cases five <;> simp [replica.publish,fileCallbacks,cacheBarriers] at run ⊢
  all_goals split_ifs at run <;> simp_all <;> rw [← run.2.2,← run.1] <;> rfl

theorem callbackReturn {g x : Gen} {other good five r s tag}
    (run : replica.publish (fileCallbacks x other good) ((g,false),none) five = ok (r,s,tag)) :
    (returnsError r tag = none ↔ r = .Published) ∧
    (returnsError r tag = some .SyncParent ↔ r = .Uncertain) ∧
    (r = .Rejected → tag ≠ none ∧ returnsError r tag = tag) ∧
    s = cacheAfter g x r := by
  obtain ⟨plain,eq⟩ := callbackSpec run
  refine ⟨?_,?_,?_,(barrierCacheRun plain).2⟩ <;>
    subst r <;> rcases tag with _|(_|_|_|_|_|_) <;> simp [returnsError,tagOutcome]

def failureTrace (other : replica.Barrier → Bool) (good : Nat → Bool) :
    replica.Publication (List replica.Barrier) where
  run failures op :=
    let pass := match op with
      | .Slot i => good i.val
      | _ => other op
    ok (pass,if pass then failures else op :: failures)

theorem onlyFailure {g x : Gen} {other good five r s tag}
    (run : replica.publish (fileCallbacks x other good) ((g,false),none) five = ok (r,s,tag)) :
    replica.publish (failureTrace other good) [] five = ok (r,tag.toList) := by
  cases five <;> simp [replica.publish,fileCallbacks,cacheBarriers,failureTrace] at run ⊢
  all_goals split_ifs at run <;> simp_all <;> rw [← run.2.2] <;> rfl

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
