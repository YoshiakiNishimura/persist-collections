import ReplicaFailureSite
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

inductive ParentPath where
  | verificationFailed
  | syncFailed
  | synced

inductive RenamePath where
  | preflightFailed
  | unacknowledged
  | acknowledged (parent : ParentPath)

def renameBit : RenamePath → Option Bool
  | .preflightFailed => some false
  | .unacknowledged => some true
  | .acknowledged _ => none

def synced : RenamePath → Bool
  | .acknowledged .synced => true
  | _ => false

def verifyFailed : RenamePath → Bool
  | .acknowledged .verificationFailed => true
  | _ => false

def pathDevice (p : RenamePath) (base : replica.Barrier → Bool) : replica.Barrier → Bool
  | .SyncParent => synced p
  | op => base op

def pathCycle {s : Ledger diff} (c : Cycle s) (p : RenamePath) : IoCycle s :=
  ⟨{c with request := {c.request with device := pathDevice p c.request.device}},renameBit p⟩

def pathAdapter (x : Gen) (other : replica.Barrier → Bool) (good : Nat → Bool)
    (p : RenamePath) (cause : replica.Barrier → E) :
    replica.Perform CallbackState where
  perform s op := do
    let failure ← match op with
      | .Rename => match p with
        | .acknowledged _ => ok none
        | .preflightFailed => failAt .Preflight (cause op)
        | .unacknowledged => failAt .Rename (cause op)
      | .SyncParent => match p with
        | .acknowledged .verificationFailed => failAt .VerifyParent (cause op)
        | .acknowledged .syncFailed => failAt .SyncParent (cause op)
        | .acknowledged .synced => ok none
        | _ => .fail .panic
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

set_option maxHeartbeats 4000000 in
theorem pathEq (x : Gen) (other : replica.Barrier → Bool) (good : Nat → Bool)
    (p : RenamePath) (cause : replica.Barrier → E) (g : Gen) (five : Bool)
    (sync : other .SyncParent = synced p) :
    replica.publish (guarded (pathAdapter x other good p cause)) ⟨((g,false),none),.Clear⟩ five =
    replica.publish (guarded (siteAdapter x other good (renameBit p) (verifyFailed p) cause))
      ⟨((g,false),none),.Clear⟩ five := by
  cases p with
  | acknowledged parent =>
    suffices pathAdapter x other good (.acknowledged parent) cause =
        siteAdapter x other good none (verifyFailed (.acknowledged parent)) cause by
      rw [this]; rfl
    unfold pathAdapter siteAdapter
    congr 1
    funext s op
    cases op <;> try rfl
    cases parent <;> simp [sync,synced,verifyFailed]
  | preflightFailed | unacknowledged =>
    cases st : other .Stage <;>
      simp [replica.publish,replica.Latched.Insts.Persist_collections_proof_kernelReplicaPublication.run,
        pathAdapter,siteAdapter,renameBit,verifyFailed,st,failAt,replica.failure_at,rememberSpec,bit,classify]
    cases a : good 0 <;> simp
    cases b : good 1 <;> simp
    cases c : good 2 <;> simp
    cases five <;> simp
    · cases sy : other .SyncStage <;> simp
    cases d : good 3 <;> simp
    cases e : good 4 <;> simp
    cases sy : other .SyncStage <;> simp

def pathRun {w : World diff} (q : Request w) (head : Word) (path : RenamePath) (cause : replica.Barrier → E) :=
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
  replica.publish (guarded (pathAdapter x other good path cause)) ⟨((roundGen diff w.round,false),none),.Clear⟩ store.five

theorem pathRunEq {s : Ledger diff} (c : Cycle s) (p : RenamePath) (head : Word)
    (cause : replica.Barrier → E) :
    let a := pathCycle c p
    pathRun a.cycle.request.toRequest head p cause =
      siteRun a.cycle.request.toRequest head a.error (verifyFailed p) cause := by
  intro a
  unfold pathRun siteRun
  dsimp only
  apply pathEq
  rfl

theorem pathStep {s t : Ledger diff} (c : Cycle s) (p : RenamePath) {e}
    (step : cycleStep s (lowerOp (opOf (pathCycle c p))) e t) :
    ReaderSafe s t ∧
    ∀ head outcome tag, cachedNext (roundGen diff s.now.world.round) false = some head →
      actualEvent (classify (renameBit p)) e = some (outcome,tag) →
      ∀ (cause : replica.Barrier → E), ∃ latch,
        pathRun (pathCycle c p).cycle.request.toRequest head p cause = ok (outcome,latch) ∧
        latch.inner.2 = tag ∧ reuse latch = ok (allowed outcome) := by
  obtain ⟨hit,readers,_⟩ := cycleObservation step
  refine ⟨readerSafeOf (observedMonotone hit) readers,?_⟩
  intro head outcome tag alloc event cause
  have ev := siteFromGuard (guardEvent (a := pathCycle c p)
    (rawStep (op := opOf (pathCycle c p)) step))
  change SiteEvent (pathCycle c p) (actualEvent (classify (renameBit p)) e) at ev
  unfold SiteEvent at ev
  rw [alloc,event] at ev
  rw [pathRunEq]
  exact ev E (verifyFailed p) cause

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
