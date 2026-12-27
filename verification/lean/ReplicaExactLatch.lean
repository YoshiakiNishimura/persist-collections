import ReplicaLatchRead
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

def returned (g x : Gen) (retire : Bool) (reply : replica.Reply) :
    replica.Outcome → replica.Latched CacheState
  | .Rejected => ⟨(g,false),.Failed⟩
  | .Published => ⟨(x,false),if retire then .Clear else .Failed⟩
  | .Uncertain => match reply with
    | .Lost => ⟨(g,false),.Uncertain⟩
    | _ => ⟨(g,true),.Failed⟩

set_option maxHeartbeats 2200000 in
theorem exactLatch (g x : Gen) (other : replica.Barrier → Bool) (good : Nat → Bool)
    (reply : replica.Reply) (five : Bool) :
    ∃ result, replica.publish (guarded (cacheReplies x other good reply))
      ⟨(g,false),.Clear⟩ five = ok (result,returned g x (other .Retire) reply result) := by
  cases st : other .Stage <;>
    simp [replica.publish,cacheReplies,st,
      replica.Latched.Insts.Persist_collections_proof_kernelReplicaPublication.run]
  · rfl
  cases a : good 0 <;> simp
  · rfl
  cases b : good 1 <;> simp
  · rfl
  cases c : good 2 <;> simp
  · rfl
  cases five <;> simp
  · cases sy : other .SyncStage <;> simp
    · rfl
    cases reply <;> cases par : other .SyncParent <;> cases rt : other .Retire <;>
      simp [returned]
  · cases d : good 3 <;> simp
    · rfl
    cases e : good 4 <;> simp
    · rfl
    cases sy : other .SyncStage <;> simp
    · rfl
    cases reply <;> cases par : other .SyncParent <;> cases rt : other .Retire <;>
      simp [returned]

theorem lostAfterSlots (g x : Gen) (other : replica.Barrier → Bool) (good : Nat → Bool)
    (five : Bool) (stage : other .Stage = true) (sync : other .SyncStage = true)
    (slots : ∀ i, i < (width five).val → good i = true) :
    replica.publish (guarded (cacheReplies x other good .Lost)) ⟨(g,false),.Clear⟩ five =
      ok (.Uncertain,⟨(g,false),.Uncertain⟩) := by
  cases five
  · simp [replica.publish,cacheReplies,stage,sync,slots 0 (by decide),slots 1 (by decide),
      slots 2 (by decide),replica.Latched.Insts.Persist_collections_proof_kernelReplicaPublication.run]
  · simp [replica.publish,cacheReplies,stage,sync,slots 0 (by decide),slots 1 (by decide),
      slots 2 (by decide),slots 3 (by decide),slots 4 (by decide),
      replica.Latched.Insts.Persist_collections_proof_kernelReplicaPublication.run]

theorem rawFromProjection {g x other good reply five result state}
    (h : projectedCache (replica.publish (guarded (cacheReplies x other good reply))
      ⟨(g,false),.Clear⟩ five) = ok (result,state)) :
    replica.publish (guarded (cacheReplies x other good reply)) ⟨(g,false),.Clear⟩ five =
      ok (result,returned g x (other .Retire) reply result) ∧
    state = cacheAfter g x result := by
  obtain ⟨out,eq⟩ := exactLatch g x other good reply five
  rw [eq] at h
  simp [projectedCache] at h
  obtain ⟨rfl,rfl⟩ := h
  exact ⟨eq,(cacheBlockedAfter eq).1⟩

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
