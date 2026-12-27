import ReplicaDiskRows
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

theorem callbackTotal (g x : Gen) (other : replica.Barrier → Bool) (good : Nat → Bool)
    (five : Bool) :
    ∃ r state tag, replica.publish (fileCallbacks x other good) ((g,false),none) five =
      ok (r,state,tag) := by
  generalize eq : replica.publish (fileCallbacks x other good) ((g,false),none) five = y
  cases five <;> simp [replica.publish,fileCallbacks,cacheBarriers] at eq <;> split_ifs at eq <;> rw [← eq] <;> exact ⟨_,_,_,rfl⟩

theorem diskCallbacks {pre body trailer attempt base other start five result final}
    (run : replica.publish (diskPublisher pre body trailer attempt base other) start five =
      ok (result,final)) (accepted : result ≠ .Rejected) (g x : Gen) :
    ∃ tag, replica.publish (fileCallbacks x other (fun i => completed (attempt i) pre body trailer))
        ((g,false),none) five = ok (result,cacheAfter g x result,tag) ∧
      tagOutcome tag = result ∧
      (returnsError result tag = some .SyncParent ↔ result = .Uncertain) := by
  have plain := (publishSequence run accepted).2
  obtain ⟨r,state,tag,cb⟩ := callbackTotal g x other
    (fun i => completed (attempt i) pre body trailer) five
  obtain ⟨cached,err⟩ := callbackSpec cb
  obtain ⟨projected,eq⟩ := barrierCacheRun cached
  rw [plain,Result.ok.injEq,Prod.mk.injEq] at projected
  subst state
  rw [projected.1]
  exact ⟨tag,cb,err,(callbackReturn cb).2.1⟩

theorem diskRestart {n xs g} (hist : CacheHistory n xs g false)
    (x : Gen) (alloc : cachedNext g false = some x.1)
    {pre body trailer attempt base other start final}
    (run : replica.publish (diskPublisher pre body trailer attempt base other) start x.2.1 =
      ok (.Published,final))
    {old active s t} (ret : Retirement old active s t) (removed : Bool)
    (policy : ∀ y ∈ xs, y.2.1 = x.2.1)
    (extras : List String) {es : List RawEntry}
    (order : es.Perm (extras.map stagedDir ++ baseline (retainedGenerations xs x n removed) [])) :
    t.view active = s.view active ∧
    replica.try_newest decimalProducer ⟨es,none,∅⟩ = ok (.Ok (some x)) := by
  obtain ⟨tag,cb,_⟩ := diskCallbacks run (by simp) g x
  exact (retirementScan hist x alloc cb ret removed policy extras order).2

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
