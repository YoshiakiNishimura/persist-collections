import ReplicaLedgerRun
import ReplicaReplyProjection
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

def cacheReplies (x : Gen) (other : replica.Barrier → Bool) (good : Nat → Bool)
    (reply : replica.Reply) : replica.Perform CacheState where
  perform s op := match op with
    | .Rename => ok (reply,match reply with
      | .Acknowledged => (s.1,true)
      | _ => s)
    | .Slot i => ok (if good i.val then .Acknowledged else .Rejected,s)
    | .SyncParent => ok (if other .SyncParent then .Acknowledged else .Lost,s)
    | .Retire => ok (if other .Retire then .Acknowledged else .Rejected,(x,false))
    | _ => ok (if other op then .Acknowledged else .Rejected,s)

def finishLatch (s : replica.Latched CacheState) : CacheState :=
  match s.state with
  | .Uncertain => (s.inner.1,true)
  | _ => s.inner

def projectedCache (run : Result (replica.Outcome × replica.Latched CacheState)) := do
  let (r,s) ← run
  ok (r,finishLatch s)

set_option maxHeartbeats 2200000 in
theorem latchProjection (g x : Gen) (other : replica.Barrier → Bool) (good : Nat → Bool)
    (reply : replica.Reply) (five : Bool) :
    projectedCache (replica.publish (guarded (cacheReplies x other good reply))
      ⟨(g,false),.Clear⟩ five) =
    replica.publish (cacheBarriers x (renameAdapter other (replyModel reply)) good)
      (g,false) five := by
  cases st : other .Stage <;>
    simp [projectedCache,replica.publish,cacheReplies,cacheBarriers,renameAdapter,st,finishLatch,
      replica.Latched.Insts.Persist_collections_proof_kernelReplicaPublication.run]
  cases a : good 0 <;> simp
  cases b : good 1 <;> simp
  cases c : good 2 <;> simp
  cases five <;> simp
  · cases sy : other .SyncStage <;> simp
    cases reply <;> cases par : other .SyncParent <;> cases rt : other .Retire <;>
      simp [replyModel]
  · cases d : good 3 <;> simp
    cases e : good 4 <;> simp
    cases sy : other .SyncStage <;> simp
    cases reply <;> cases par : other .SyncParent <;> cases rt : other .Retire <;>
      simp [replyModel]

theorem cacheBlockedAfter {g x other good reply five result latch}
    (run : replica.publish (guarded (cacheReplies x other good reply))
      ⟨(g,false),.Clear⟩ five = ok (result,latch)) :
    finishLatch latch = cacheAfter g x result ∧
    ((finishLatch latch).2 = true ↔ result = .Uncertain) ∧
    (result = .Uncertain → cachedNext (finishLatch latch).1 (finishLatch latch).2 = none) := by
  have projected := latchProjection g x other good reply five
  rw [run] at projected
  simp [projectedCache] at projected
  have state := (barrierCacheRun projected.symm).2
  rw [state]
  cases result <;> simp [cacheAfter,cachedNext]

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
