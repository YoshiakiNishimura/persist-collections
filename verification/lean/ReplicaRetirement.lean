import ReplicaFinalDetach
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

-- Missing handles and failed metadata checks stop before any child unlink.
def retireGuard (old : Option DirKey) (active : DirKey) (named : Option DirKey) :=
  match old with
  | none => none
  | some key => if key = active ∨ named ≠ some key then none else some key

inductive Retirement (old : Option DirKey) (active : DirKey) (s : StageFS) : StageFS → Prop where
  | stop : Retirement old active s s
  | sweep {key t} (allow : retireGuard old active s.named = some key)
      (steps : PinnedSweep key s t) : Retirement old active s t

theorem retireFrame {old active s t} (ret : Retirement old active s t) :
    t.view active = s.view active := by
  cases ret with
  | stop => rfl
  | @sweep key t allow steps =>
    have ne : active ≠ key := by
      cases old <;> simp [retireGuard] at allow
      grind
    obtain ⟨bytes,dirs⟩ := sweepFrame steps
    simp [StageFS.view,bytes,dirs active ne]

theorem retireWinner {n xs g} (hist : CacheHistory n xs g false)
    (x : Gen) (alloc : cachedNext g false = some x.1)
    {other good five state tag}
    (run : replica.publish (fileCallbacks x other good) ((g,false),none) five =
      ok (.Published,state,tag))
    {old active s t} (ret : Retirement old active s t) (removed : Bool) :
    let cut := cacheCut xs n x true removed .Published
    state = (x,false) ∧ replica.newest source cut.2 = ok (some x) ∧
      t.view active = s.view active := by
  obtain ⟨plain,_⟩ := callbackSpec run
  have eq : state = (x,false) := (barrierCacheRun plain).2
  have history := barrierHistory hist x alloc plain true removed
  rw [eq] at history
  exact ⟨eq,(cacheInvariant history).2 rfl,retireFrame ret⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
