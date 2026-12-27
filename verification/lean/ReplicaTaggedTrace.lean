import ReplicaTaggedLatch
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
def taggedRun {w : World diff} (q : Request w) (head : Word) (reply : replica.Reply) :=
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
  replica.publish (guarded (trackError (cacheReplies x other good reply))) ⟨((roundGen diff w.round,false),none),.Clear⟩ store.five

def actualEvent (reply : replica.Reply) (e : Event) : Event :=
  e.map fun p => (p.1,actualTag reply p.2)

structure Operation (s : Ledger diff) where
  cycle : Cycle s
  reply : replica.Reply

def lowerOp {s : Ledger diff} (op : Operation s) : Cycle s :=
  { op.cycle with
    request := adapted op.cycle.request op.reply
    cleanup := fun e => op.cycle.cleanup (actualEvent op.reply e) }

def lostOp : replica.Reply → replica.Barrier
  | .Lost => .Rename
  | _ => .SyncParent

def RawEvent {s : Ledger diff} (op : Operation s) (e : Event) : Prop :=
  let q := op.cycle.request
  let g := roundGen diff s.now.world.round
  match cachedNext g false,e with
  | none,none => g.1.val = U64.max
  | some head,some (outcome,tag) =>
    ∃ latch, taggedRun q.toRequest head op.reply = ok (outcome,latch) ∧
      latch.inner.2 = tag ∧
      (returnsError outcome tag = none ↔ outcome = .Published) ∧
      (outcome = .Uncertain → tag =
        some (lostOp op.reply))
  | _,_ => False

theorem rawStep {s u : Ledger diff} {op : Operation s} {event}
    (step : cycleStep s (lowerOp op) event u) :
    RawEvent op (actualEvent op.reply event) := by
  have hit := (cycleObservation step).1
  unfold observed at hit
  unfold RawEvent
  dsimp only
  cases alloc : cachedNext (roundGen diff s.now.world.round) false <;> rw [alloc] at hit
  · cases event
    · exact hit.1
    · contradiction
  · rename_i head
    match event with
    | none => contradiction
    | some (outcome,tag) =>
      simp only at hit
      have cb := hit.1
      unfold execution at cb
      simp only [lowerOp,adapted,gatedRename] at cb
      let q := op.cycle.request
      let x : Gen := (head,q.d.five,if diff then .diff else .log)
      let latch := taggedReturn (roundGen diff s.now.world.round) x (q.device .Retire)
        op.reply outcome tag
      have run : taggedRun q.toRequest head op.reply = ok (outcome,latch) := by
        unfold taggedRun
        dsimp only
        rw [taggedProjection,cb]
        simp [latch,x,q,checkedStage,emitGate,codecGate]
      have post := actualError run
      refine ⟨latch,run,rfl,post.1,?_⟩
      have err {g x other good reply five result l}
          (okRun : replica.publish (guarded (trackError (cacheReplies x other good reply)))
            ⟨((g,false),none),.Clear⟩ five = ok (result,l)) (uncertain : result = .Uncertain) :
          l.inner.2 = some (lostOp reply) := by
        cases reply <;> exact (actualError okRun).2.1 uncertain
      exact err run

abbrev Operator (diff : Bool) := (s : Ledger diff) → Operation s

def lowerPolicy (op : Operator diff) : Policy diff := fun s => lowerOp (op s)

def records (s : Ledger diff) : List (Operator diff) → List (Event × Ledger diff) → Prop
  | [],[] => True
  | act::rest,(e,t)::log =>
    RawEvent (act s) (actualEvent (act s).reply e) ∧ ReaderSafe s t ∧ records t rest log
  | _,_ => False

theorem everyRecord {s v : Ledger diff} {ops : List (Operator diff)} {log}
    (run : Execution s (ops.map lowerPolicy) log v) :
    records s ops log ∧ ReaderSafe s v := by
  refine ⟨?_,(allExecutions run).1⟩
  induction ops generalizing s log with
  | nil =>
    cases run
    trivial
  | cons op rest ih =>
    cases run with
    | cons step tail =>
      obtain ⟨hit,readers,_⟩ := cycleObservation step
      exact ⟨rawStep (op := op s) step,readerSafeOf (observedMonotone hit) readers,ih tail⟩

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
