import ReplicaCacheLatch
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
variable {diff : Bool}

theorem gatedRename (h b l : Size) (d : Storage) (head : Word) (p : PriorImage)
    (os : List Word) (edits : List DiskEdit) (encoded : Option Buffer)
    (device : replica.Barrier → Bool) (reply : replica.Reply) :
    checkedStage h b l (emitGate d head p os edits
      (codecGate encoded (renameAdapter device (replyModel reply)))) =
    renameAdapter (checkedStage h b l (emitGate d head p os edits
      (codecGate encoded device))) (replyModel reply) := by
  funext op
  cases op <;> cases reply <;> rfl

def adapted {s : Backed diff} (q : Input s) (reply : replica.Reply) : Input s :=
  { q with device := renameAdapter q.device (replyModel reply) }

def latchedRun {w : World diff} (q : Request w) (head : Word) (reply : replica.Reply) :=
  let p := recoveredPrior w.history q.ghost
  let os := w.round.plan.parts.map Descriptor.origin
  let edits := stagedEdits w.history q.ghost q.bytes
  let store := computeLoads q.d q.blocks.old q.initial q.success head p os edits
  let x : Gen := (head,store.five,if diff then .diff else .log)
  let pre := generationHeader x
  let encoded := encodedRows q.encode store q.bytes head p os edits
  let body := encoded.getD q.bytes
  let gated := emitGate store head p os edits (codecGate encoded q.device)
  let other := checkedStage pre.len body.len (UScalar.ofNatCore vecLimit (by unfold vecLimit; scalar_tac)) gated
  let good := fun i => completed (q.attempt i) pre body (Array.to_slice (sealBytes q.digest pre body))
  replica.publish (guarded (cacheReplies x other good reply)) ⟨(roundGen diff w.round,false),.Clear⟩ store.five

def onHandle {α : Type} (state : CacheState) (read : Unit → α) : Option α :=
  if state.2 then none else some (read ())

theorem latchRead {s : Backed diff} (q : Input s) (reply : replica.Reply)
    {head} (alloc : cachedNext (roundGen diff s.world.round) false = some head) :
    ∃ result state t, projectedCache (latchedRun q.toRequest head reply) = ok (result,state) ∧
      (state.2 = true ↔ result = .Uncertain) ∧
      (∀ read : Unit → Result (Option Payload), onHandle state read = none ↔ result = .Uncertain) ∧
      (result = .Uncertain → cachedNext state.1 state.2 = none) ∧
      ExtendsDisk s t ∧ SafeFrom s.world t.world ∧
      ∀ slots, readNamedFull t.world.round.files slots t.world.round.vote t.world.round.head
        diff t.world.round.store = ok (some (raw (if firstVisible q.kept result then
          q.bytes else s.world.round.bytes).val)) := by
  obtain ⟨event,t,hit,step,path⟩ := physicalStep s (adapted q reply)
  unfold observed at hit
  rw [alloc] at hit
  match event with
  | none => contradiction
  | some (result,tag) =>
    simp only at hit
    obtain ⟨cb,_,_,_,bytes⟩ := hit
    unfold execution at cb
    simp only [adapted,gatedRename] at cb
    have run := (callbackSpec cb).1
    let x : Gen := (head,q.d.five,if diff then .diff else .log)
    refine ⟨result,cacheAfter (roundGen diff s.world.round) x result,t,?_,?_,?_,?_,step,
      concatenate path .refl,?_⟩
    · unfold latchedRun
      simp only [latchProjection]
      exact run
    · cases result <;> simp [cacheAfter]
    · intro read; cases result <;> simp [onHandle,cacheAfter]
    · intro uncertain
      simp [uncertain,cacheAfter,cachedNext]
    · intro slots
      have full := (historyRead (crashInvariant t.world.history).1 slots).1
      rw [bytes] at full
      exact full

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
