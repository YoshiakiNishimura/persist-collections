import ReplicaAllLedger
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

def trackError {P : Type} (io : replica.Perform P) :
    replica.Perform (P × Option replica.Barrier) where
  perform s op := do
    let (reply,t) ← io.perform s.1 op
    let tag := match reply with
      | .Acknowledged => s.2
      | _ => some op
    ok (reply,t,tag)

def actualTag (reply : replica.Reply) (tag : Option replica.Barrier) :=
  match reply,tag with
  | .Lost,some .SyncParent => some replica.Barrier.Rename
  | _,_ => tag

def taggedReturn (g x : Gen) (retire : Bool) (reply : replica.Reply)
    (outcome : replica.Outcome) (tag : Option replica.Barrier) : replica.Latched CallbackState :=
  let latch := returned g x retire reply outcome
  ⟨(latch.inner,actualTag reply tag),latch.state⟩

set_option maxHeartbeats 3000000 in
theorem taggedProjection (g x : Gen) (other : replica.Barrier → Bool) (good : Nat → Bool)
    (reply : replica.Reply) (five : Bool) :
    replica.publish (guarded (trackError (cacheReplies x other good reply)))
      ⟨((g,false),none),.Clear⟩ five =
    (do let (result,_,tag) ← replica.publish
          (fileCallbacks x (renameAdapter other (replyModel reply)) good) ((g,false),none) five
        ok (result,taggedReturn g x (other .Retire) reply result tag)) := by
  cases st : other .Stage <;>
    simp [replica.publish,cacheReplies,cacheBarriers,fileCallbacks,renameAdapter,trackError,st,
      replica.Latched.Insts.Persist_collections_proof_kernelReplicaPublication.run]
  · cases reply <;> rfl
  cases a : good 0 <;> simp
  · cases reply <;> rfl
  cases b : good 1 <;> simp
  · cases reply <;> rfl
  cases c : good 2 <;> simp
  · cases reply <;> rfl
  cases five <;> simp
  · cases sy : other .SyncStage <;> simp
    · cases reply <;> rfl
    cases reply <;> cases par : other .SyncParent <;> cases rt : other .Retire <;>
      simp [replyModel,taggedReturn,returned,actualTag]
  · cases d : good 3 <;> simp
    · cases reply <;> rfl
    cases e : good 4 <;> simp
    · cases reply <;> rfl
    cases sy : other .SyncStage <;> simp
    · cases reply <;> rfl
    cases reply <;> cases par : other .SyncParent <;> cases rt : other .Retire <;>
      simp [replyModel,taggedReturn,returned,actualTag]

theorem actualError {g x other good reply five outcome latch}
    (run : replica.publish (guarded (trackError (cacheReplies x other good reply)))
      ⟨((g,false),none),.Clear⟩ five = ok (outcome,latch)) :
    (returnsError outcome latch.inner.2 = none ↔ outcome = .Published) ∧
    (outcome = .Uncertain → latch.inner.2 =
      some (match reply with | .Lost => replica.Barrier.Rename | _ => .SyncParent)) ∧
    (latch.inner.2 = some .Retire → outcome = .Published) := by
  obtain ⟨r,state,tag,cb⟩ := callbackTotal g x (renameAdapter other (replyModel reply)) good five
  have eq := (callbackSpec cb).2
  rw [taggedProjection,cb] at run
  simp at run
  obtain ⟨rfl,rfl⟩ := run
  subst r
  rcases tag with _|(_|_|_|_|_|_) <;> cases reply <;>
    simp [returnsError,tagOutcome,taggedReturn,actualTag]

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
