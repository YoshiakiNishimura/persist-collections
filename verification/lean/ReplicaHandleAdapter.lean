import ReplicaTaggedTrace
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

def classify : Option Bool → replica.Reply
  | none => .Acknowledged
  | some true => .Lost
  | some false => .Rejected

theorem classifySpec (error : Option Bool) :
    replica.classify_reply error = ok (classify error) := by
  rcases error with _|(_|_) <;> rfl

theorem keepFailure (state : replica.Latch) :
    replica.finish_failed true state = ok true := by
  rfl

theorem finishSpec (latch : replica.Latched CacheState) :
    replica.finish_failed latch.inner.2 latch.state = ok (finishLatch latch).2 := by
  rcases latch with ⟨⟨g,b⟩,l⟩
  cases l <;> cases b <;> rfl

theorem openSpec (failed : Bool) :
    replica.handle_open failed = ok (!failed) := by
  cases failed <;> rfl

def allowed : replica.Outcome → Bool
  | .Uncertain => false
  | _ => true

theorem extractedGuard {g x other good reply five result latch}
    (run : replica.publish (guarded (cacheReplies x other good reply))
      ⟨(g,false),.Clear⟩ five = ok (result,latch)) :
    (do let failed ← replica.finish_failed latch.inner.2 latch.state
        replica.handle_open failed) =
      ok (allowed result) := by
  have state := (cacheBlockedAfter run).1
  rw [finishSpec,state]
  cases result <;> simp [cacheAfter,openSpec,allowed]

def fromError (x : Gen) (other : replica.Barrier → Bool) (good : Nat → Bool)
    (rename : Option Bool) : replica.Perform CacheState where
  perform s op := do
    let err := match op with
      | .Rename => rename
      | .SyncParent => if other .SyncParent then none else some true
      | .Slot i => if good i.val then none else some false
      | _ => if other op then none else some false
    let next := match op with
      | .Rename => if rename.isNone then (s.1,true) else s
      | .Retire => (x,false)
      | _ => s
    let reply ← replica.classify_reply err
    ok (reply,next)

theorem fromErrorEq (x : Gen) (other : replica.Barrier → Bool) (good : Nat → Bool)
    (rename : Option Bool) :
    fromError x other good rename = cacheReplies x other good (classify rename) := by
  unfold fromError cacheReplies
  congr 1
  funext s op
  cases op <;> simp [classifySpec] <;> split_ifs <;>
    rcases rename with _|(_|_) <;> first | rfl | contradiction

variable {diff : Bool}
def classifiedRun {w : World diff} (q : Request w) (head : Word) (err : Option Bool) :=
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
  replica.publish (guarded (fromError x other good err)) ⟨(roundGen diff w.round,false),.Clear⟩ store.five

theorem classifiedEq {w : World diff} (q : Request w) (head : Word) (err : Option Bool) :
    classifiedRun q head err = latchedRun q head (classify err) := by
  simp only [classifiedRun,latchedRun,fromErrorEq]

theorem handleCTL {s : Backed diff} (q : Input s) (err : Option Bool)
    {head} (alloc : cachedNext (roundGen diff s.world.round) false = some head) :
    ∃ result latch t, classifiedRun q.toRequest head err = ok (result,latch) ∧
      (do let failed ← replica.finish_failed latch.inner.2 latch.state
          replica.handle_open failed) =
        ok (allowed result) ∧
      ExtendsDisk s t ∧ SafeFrom s.world t.world ∧
      ∀ slots, readNamedFull t.world.round.files slots t.world.round.vote t.world.round.head
        diff t.world.round.store = ok (some (raw (if firstVisible q.kept result then
          q.bytes else s.world.round.bytes).val)) := by
  rw [classifiedEq]
  obtain ⟨⟨result,latch,run⟩,post⟩ := rawCTL q (classify err) alloc
  obtain ⟨_,_,_,_,_,_,t,step,safe,read⟩ := post result latch run
  refine ⟨result,latch,t,run,?_,step,safe,read⟩
  unfold latchedRun at run
  dsimp only at run
  exact extractedGuard run

theorem lostGuard (g x : Gen) (other : replica.Barrier → Bool) (good : Nat → Bool)
    (five : Bool) (stage : other .Stage = true) (sync : other .SyncStage = true)
    (slots : ∀ i, i < (width five).val → good i = true) :
    (do let (_,latch) ← replica.publish (guarded (fromError x other good (some true)))
          ⟨(g,false),.Clear⟩ five
        let failed ← replica.finish_failed latch.inner.2 latch.state
        replica.handle_open failed) = ok false := by
  rw [fromErrorEq,show classify (some true) = .Lost from rfl,
    lostAfterSlots g x other good five stage sync slots]
  simp [replica.finish_failed,openSpec]

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
