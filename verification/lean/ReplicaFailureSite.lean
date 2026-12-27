import ReplicaBarrierAdapter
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

def exposed : replica.FailureSite → Bool
  | .Rename | .VerifyParent | .SyncParent => true
  | .Stage | .Slot | .SyncStage | .Preflight | .Retire => false

theorem siteSpec (site : replica.FailureSite) (e : E) :
    (do let err ← replica.failure_at site e
        replica.decode_failure (some err)) =
      ok (if exposed site then replica.Reply.Lost else .Rejected, some e) := by
  cases site <;> simp [replica.failure_at,decodeSpec,bit,payload,classify,exposed]

def renameError (err : Option Bool) (e : E) : Option (replica.BarrierError E) :=
  match err with
  | none => none
  | some false => some (.Ordinary e)
  | some true => some (.Lost e)

def failAt (site : replica.FailureSite) (e : E) : Result (Option (replica.BarrierError E)) := do
  let err ← replica.failure_at site e
  ok (some err)

def siteAdapter (x : Gen) (other : replica.Barrier → Bool) (good : Nat → Bool)
    (err : Option Bool) (verify : Bool) (cause : replica.Barrier → E) :
    replica.Perform CallbackState where
  perform s op := do
    let failure ← match op with
      | .Rename => match err with
        | none => ok none
        | some false => failAt .Preflight (cause op)
        | some true => failAt .Rename (cause op)
      | .SyncParent => if other op then ok none else
          failAt (if verify then .VerifyParent else .SyncParent) (cause op)
      | .Slot i => if good i.val then ok none else failAt .Slot (cause op)
      | .Stage => if other op then ok none else failAt .Stage (cause op)
      | .SyncStage => if other op then ok none else failAt .SyncStage (cause op)
      | .Retire => if other op then ok none else failAt .Retire (cause op)
    let next := match op with
      | .Rename => if failure.isNone then (s.1.1,true) else s.1
      | .Retire => (x,false)
      | _ => s.1
    let (reply,tag) ← remember op s.2 failure
    ok (reply,next,tag)

theorem siteEq (x : Gen) (other : replica.Barrier → Bool) (good : Nat → Bool)
    (err : Option Bool) (verify : Bool) (cause : replica.Barrier → E) :
    siteAdapter x other good err verify cause =
      barrierAdapter x other good (renameError err (cause .Rename)) cause := by
  unfold siteAdapter barrierAdapter
  congr 1
  funext s op
  cases op <;> rcases err with _|(_|_) <;> cases verify <;>
    simp [renameError,failAt,replica.failure_at] <;> split_ifs <;> simp

def siteRun {w : World diff} (q : Request w) (head : Word) (err : Option Bool) (verify : Bool) (cause : replica.Barrier → E) :=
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
  replica.publish (guarded (siteAdapter x other good err verify cause)) ⟨((roundGen diff w.round,false),none),.Clear⟩ store.five

theorem siteRunEq {w : World diff} (q : Request w) (head : Word)
    (err : Option Bool) (verify : Bool) (cause : replica.Barrier → E) :
    siteRun q head err verify cause = taggedRun q head (classify err) := by
  have eq : bit (renameError err (cause .Rename)) = err := by
    rcases err with _|(_|_) <;> rfl
  simp only [siteRun,taggedRun,siteEq,barrierEq,eq]

def SiteEvent {s : Ledger diff} (a : IoCycle s) (e : Event) : Prop :=
  match cachedNext (roundGen diff s.now.world.round) false,e with
  | none,none => (roundGen diff s.now.world.round).1.val = U64.max
  | some head,some (outcome,tag) =>
    ∀ (T : Type) (verify : Bool) (cause : replica.Barrier → T),
      ∃ latch, siteRun a.cycle.request.toRequest head a.error verify cause = ok (outcome,latch) ∧
        latch.inner.2 = tag ∧ reuse latch = ok (allowed outcome)
  | _,_ => False

theorem siteFromGuard {s : Ledger diff} {a : IoCycle s} {e}
    (guard : GuardedEvent a e) : SiteEvent a e := by
  unfold GuardedEvent at guard
  unfold SiteEvent
  cases alloc : cachedNext (roundGen diff s.now.world.round) false <;>
    rw [alloc] at guard <;> cases e <;> try exact guard
  rename_i pair
  obtain ⟨outcome,tag⟩ := pair
  obtain ⟨l,run,eq,permission⟩ := guard
  intro T verify cause
  refine ⟨l,?_,eq,permission⟩
  rw [siteRunEq]
  simpa [classifySpec] using run

theorem siteCTL {s v : Ledger diff} {ops : List (IoPolicy diff)} {log}
    (run : Execution s (ops.map ioLower) log v) :
    ioRecords (fun u a e t =>
      SiteEvent a (actualEvent (classify a.error) e) ∧ ReaderSafe u t) s ops log ∧
      ReaderSafe s v := by
  refine ⟨liftIo _ ?_ run,(allExecutions run).1⟩
  intro u a e t step
  obtain ⟨hit,readers,_⟩ := cycleObservation step
  exact ⟨siteFromGuard (guardEvent (a := a) (rawStep (op := opOf a) step)),
    readerSafeOf (observedMonotone hit) readers⟩

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
