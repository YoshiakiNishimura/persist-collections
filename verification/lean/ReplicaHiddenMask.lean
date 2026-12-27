import ReplicaRoundMask
import ReplicaHiddenRound
import ReplicaNamedCrash
import ReplicaPrivateRetry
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

def afterStage (base : PartBacking) (stage : Staging) : PartBacking :=
  { base with bytes := stage.bytes }

theorem stageProjection {base : PartBacking} {stage}
    (prefixRun : PrivateRun (inFolder base.folder) base.bytes stage)
    (r : NamedRound) (bad : List Nat) (damage : PartKey → ReplicaSize.Row) :
    observeRound (afterStage base stage) r bad damage = observeRound base r bad damage := by
  have eq := hiddenFiles (fs := snapshotOf base bad) prefixRun base.path
    r.store.five r.plan.parts.length damage
  change { r with files := folderFiles base.folder base.path (stagedInodes (snapshotOf base bad) stage) r.store.five r.plan.parts.length damage } = _
  rw [eq]
  rfl

theorem refreshCurrent {diff xs r last base} (h : Refreshable diff xs r last base) :
    CrashRounds diff xs r last := by
  obtain ⟨bad,damage,limit,eq⟩ := h.1
  exact eq ▸ h.2 bad damage limit

theorem reobserve {diff xs r last base} (h : Refreshable diff xs r last base)
    (bad : List Nat) (damage : PartKey → ReplicaSize.Row) (limit : withinBudget base r bad) :
    Refreshable diff xs (observeRound base r bad damage) last base :=
  ⟨⟨bad,damage,limit,rfl⟩,h.2⟩

theorem hiddenRefresh {diff xs r last base x other good result state kept stage}
    (h : Refreshable diff xs r last base)
    (prefixRun : PrivateRun (inFolder base.folder) base.bytes stage)
    (alloc : cachedNext (roundGen diff r) false = some x.1)
    (policy : x.2.1 = r.store.five)
    (run : replica.publish (cacheBarriers x other good) (roundGen diff r,false) r.store.five =
      ok (result,state))
    (hidden : firstVisible kept result = false) (removed : Bool) :
    Refreshable diff (cacheCut xs r.head.val x kept removed result).2 r
      (acknowledged last x result) (afterStage base stage) := by
  constructor
  · obtain ⟨bad,damage,limit,eq⟩ := h.1
    exact ⟨bad,damage,limit,(stageProjection prefixRun r bad damage).trans eq⟩
  · intro bad damage limit
    rw [stageProjection prefixRun]
    have past := h.2 bad damage limit
    apply CrashRounds.reboot (removed := removed) past alloc policy run
    rw [hidden]
    exact .hidden

theorem interruptedRefresh {diff xs r last base stage}
    (h : Refreshable diff xs r last base)
    (prefixRun : PrivateRun (inFolder base.folder) base.bytes stage) :
    Refreshable diff xs r last (afterStage base stage) := by
  obtain ⟨bad,damage,limit,eq⟩ := h.1
  refine ⟨⟨bad,damage,limit,(stageProjection prefixRun r bad damage).trans eq⟩,?_⟩
  intro mask response budget
  rw [stageProjection prefixRun]
  exact h.2 mask response budget

inductive FaultHistory (diff : Bool) :
    List Gen → NamedRound → Nat → PartBacking → Prop where
  | start {xs r last base} (h : Refreshable diff xs r last base) :
      FaultHistory diff xs r last base
  | observe {xs r last base} (past : FaultHistory diff xs r last base)
      (bad : List Nat) (damage : PartKey → ReplicaSize.Row) (limit : withinBudget base r bad) :
      FaultHistory diff xs (observeRound base r bad damage) last base
  | interrupt {xs r last base stage} (past : FaultHistory diff xs r last base)
      (prefixRun : PrivateRun (inFolder base.folder) base.bytes stage) :
      FaultHistory diff xs r last (afterStage base stage)
  | hidden {xs r last base stage x other good result state kept removed}
      (past : FaultHistory diff xs r last base)
      (prefixRun : PrivateRun (inFolder base.folder) base.bytes stage)
      (alloc : cachedNext (roundGen diff r) false = some x.1)
      (policy : x.2.1 = r.store.five)
      (run : replica.publish (cacheBarriers x other good) (roundGen diff r,false) r.store.five =
        ok (result,state))
      (hidden : firstVisible kept result = false) :
      FaultHistory diff (cacheCut xs r.head.val x kept removed result).2 r
        (acknowledged last x result) (afterStage base stage)

theorem faultInvariant {diff xs r last base} (hist : FaultHistory diff xs r last base) :
    Refreshable diff xs r last base := by
  induction hist with
  | start h => exact h
  | observe _ bad damage limit ih => exact reobserve ih bad damage limit
  | interrupt _ run ih => exact interruptedRefresh ih run
  | hidden _ prefixRun alloc policy run hidden ih =>
    exact hiddenRefresh ih prefixRun alloc policy run hidden _


theorem nextFaultEpoch {diff xs r last base x other good result state kept next}
    (past : FaultHistory diff xs r last base)
    (alloc : cachedNext (roundGen diff r) false = some x.1)
    (policy : x.2.1 = r.store.five)
    (run : replica.publish (cacheBarriers x other good) (roundGen diff r,false) r.store.five =
      ok (result,state))
    (visible : firstVisible kept result = true)
    (link : roundGen diff next = x) (done : CompletedRound diff r next) (removed : Bool) :
    ∃ backing, FaultHistory diff (cacheCut xs r.head.val x kept removed result).2 next
      (acknowledged last x result) backing := by
  obtain ⟨backing,h⟩ := visibleBacking (refreshCurrent (faultInvariant past))
    alloc policy run visible link done removed
  exact ⟨backing,.start h⟩

theorem faultRead {diff xs r last base} (past : FaultHistory diff xs r last base)
    {after} (changes : PrivateChanges (baseline xs []) after)
    (ghost : Nat → ReplicaVote.Slots) :
    last ≤ r.head.val ∧
    replica.try_newest decimalProducer ⟨after,none,∅⟩ = ok (.Ok (some (roundGen diff r))) ∧
    readNamedFull r.files ghost r.vote r.head diff r.store = ok (some (raw r.bytes.val)) ∧
    ∃ p, readNamedPrior r.files ghost r.vote r.head diff r.store =
      ok (some p) ∧ p.current = r.bytes := by
  obtain ⟨history,cache,uniform,lower⟩ :=
    crashInvariant (refreshCurrent (faultInvariant past))
  exact ⟨lower,(privateScan changes).trans (scanBaseline cache uniform []),historyRead history ghost⟩

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
