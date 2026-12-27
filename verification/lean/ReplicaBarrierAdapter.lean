import ReplicaDecodedFailure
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

variable {E : Type}

def barrierAdapter (x : Gen) (other : replica.Barrier → Bool) (good : Nat → Bool)
    (rename : Option (replica.BarrierError E)) (cause : replica.Barrier → E) :
    replica.Perform CallbackState where
  perform s op := do
    let failure := match op with
      | .Rename => rename
      | .SyncParent => if other .SyncParent then none else some (.Lost (cause op))
      | .Slot i => if good i.val then none else some (.Ordinary (cause op))
      | _ => if other op then none else some (.Ordinary (cause op))
    let next := match op with
      | .Rename => if rename.isNone then (s.1.1,true) else s.1
      | .Retire => (x,false)
      | _ => s.1
    let (reply,tag) ← remember op s.2 failure
    ok (reply,next,tag)

theorem barrierEq (x : Gen) (other : replica.Barrier → Bool) (good : Nat → Bool)
    (rename : Option (replica.BarrierError E)) (cause : replica.Barrier → E) :
    barrierAdapter x other good rename cause =
      trackError (cacheReplies x other good (classify (bit rename))) := by
  unfold barrierAdapter trackError cacheReplies
  congr 1
  funext s op
  cases op <;> simp [rememberSpec] <;> split_ifs <;>
    rcases rename with _|(_|_) <;> first | contradiction | simp [bit,classify]

def barrierRun {w : World diff} (q : Request w) (head : Word) (rename : Option (replica.BarrierError E)) (cause : replica.Barrier → E) :=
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
  replica.publish (guarded (barrierAdapter x other good rename cause)) ⟨((roundGen diff w.round,false),none),.Clear⟩ store.five

theorem barrierRunEq {w : World diff} (q : Request w) (head : Word)
    (rename : Option (replica.BarrierError E)) (cause : replica.Barrier → E) :
    barrierRun q head rename cause = taggedRun q head (classify (bit rename)) := by
  simp only [barrierRun,taggedRun,barrierEq]

def BarrierEvent {s : Ledger diff} (a : IoCycle s) (e : Event) : Prop :=
  match cachedNext (roundGen diff s.now.world.round) false,e with
  | none,none => (roundGen diff s.now.world.round).1.val = U64.max
  | some head,some (outcome,tag) =>
    ∀ (T : Type) (rename : Option (replica.BarrierError T)) (cause : replica.Barrier → T),
      bit rename = a.error →
      ∃ latch, barrierRun a.cycle.request.toRequest head rename cause = ok (outcome,latch) ∧
        latch.inner.2 = tag ∧ reuse latch = ok (allowed outcome)
  | _,_ => False

theorem fromGuard {s : Ledger diff} {a : IoCycle s} {e}
    (guard : GuardedEvent a e) : BarrierEvent a e := by
  unfold GuardedEvent at guard
  unfold BarrierEvent
  cases alloc : cachedNext (roundGen diff s.now.world.round) false <;>
    rw [alloc] at guard <;> cases e <;> try exact guard
  rename_i pair
  obtain ⟨outcome,tag⟩ := pair
  obtain ⟨l,run,eq,permission⟩ := guard
  intro T rename cause h
  refine ⟨l,?_,eq,permission⟩
  rw [barrierRunEq,h]
  simpa [classifySpec] using run

theorem barrierCTL {s v : Ledger diff} {ops : List (IoPolicy diff)} {log}
    (run : Execution s (ops.map ioLower) log v) :
    ioRecords (fun u a e t =>
      BarrierEvent a (actualEvent (classify a.error) e) ∧ ReaderSafe u t) s ops log ∧
      ReaderSafe s v := by
  refine ⟨liftIo _ ?_ run,(allExecutions run).1⟩
  intro u a e t step
  obtain ⟨hit,readers,_⟩ := cycleObservation step
  exact ⟨fromGuard (guardEvent (a := a) (rawStep (op := opOf a) step)),
    readerSafeOf (observedMonotone hit) readers⟩

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
