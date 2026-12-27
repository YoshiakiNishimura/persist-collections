import ReplicaCarry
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

structure Backed (diff : Bool) where
  world : World diff
  image : DiskImage diff world.round

structure Input (s : Backed diff) extends Request s.world where
  disk : initial = s.image.base.bytes
  fresh : s.image.ceiling ≤ blocks.floor

def ExtendsDisk (s t : Backed diff) :=
  Preserves s.image t.image.base.bytes ∧ s.image.ceiling ≤ t.image.ceiling

def Renewable (s : Backed diff) :=
  Refreshable diff s.world.generations s.world.round s.world.last s.image.base

def independentSlots (s : Backed diff) := IndependentRows s.world.round s.image.base

theorem physicalStepRows (s : Backed diff) (input : Input s) :
    ∃ event t, observed input.toRequest event t.world ∧ ExtendsDisk s t ∧
      Reach (machine diff) (point s.world) (point t.world) ∧
      (Renewable s ∨ t.world.round.head ≠ s.world.round.head → Renewable t) ∧
      (independentSlots s ∨ t.world.round.head ≠ s.world.round.head → independentSlots t) := by
  rcases input with ⟨q,disk,fresh⟩
  let w := s.world
  let r := w.round
  cases alloc : cachedNext (roundGen diff r) false with
  | none =>
    have blocked := (cacheBlocked (crashInvariant w.history).2.1).mp alloc
    refine ⟨none,s,?_,⟨fun _ _ => rfl,le_rfl⟩,.refl,fun h => h.resolve_right (fun ne => ne rfl),fun h => h.resolve_right (fun ne => ne rfl)⟩
    change observed q none w
    unfold observed
    change cachedNext (roundGen diff w.round) false = none at alloc
    rw [alloc]
    exact ⟨by simpa using blocked,rfl⟩
  | some head =>
    let p := recoveredPrior w.history q.ghost
    let os := r.plan.parts.map Descriptor.origin
    let edits := stagedEdits w.history q.ghost q.bytes
    let store := computeLoads q.d q.blocks.old s.image.base.bytes q.success head p os edits
    let x : Gen := (head,store.five,if diff then .diff else .log)
    let pre := generationHeader x
    let encoded := encodedRows q.encode store q.bytes head p os edits
    let body := encoded.getD q.bytes
    let gate := codecGate encoded q.device
    let gated := emitGate store head p os edits gate
    let other := checkedStage pre.len body.len (UScalar.ofNatCore vecLimit (by unfold vecLimit; scalar_tac)) gated
    let good := fun i => completed (q.attempt i) pre body (Array.to_slice (sealBytes q.digest pre body))
    obtain ⟨result,state,tag,cb⟩ := callbackTotal (roundGen diff r) x other good store.five
    obtain ⟨cached,err⟩ := callbackSpec cb
    obtain ⟨plain,eq⟩ := barrierCacheRun cached
    subst state
    have run : execution q head = ok (result,cacheAfter (roundGen diff r) x result,tag) := by
      unfold execution
      rw [disk]
      exact cb
    let cut := cacheCut w.generations r.head.val x q.kept q.removed result
    have advance := ackAdvance w.history x alloc result
    cases visible : firstVisible q.kept result with
    | false =>
      have same : store.five = r.store.five := q.policy
      rw [same] at cached
      have reboot : CrashRounds diff cut.2 r (acknowledged w.last x result) := by
        apply CrashRounds.reboot (removed := q.removed) w.history alloc same cached
        rw [visible]
        exact .hidden
      let u : World diff := ⟨_,r,_,reboot⟩
      let t : Backed diff := ⟨u,s.image⟩
      have keep : Renewable s ∨ t.world.round.head ≠ s.world.round.head → Renewable t := by
        intro prior
        have old := prior.resolve_right (fun ne => ne rfl)
        change Refreshable diff cut.2 r (acknowledged w.last x result) s.image.base
        refine ⟨s.image.backed,?_⟩
        intro mask damage small
        apply CrashRounds.reboot (x := x) (removed := q.removed) (old.2 mask damage small) alloc same cached
        rw [visible]
        exact .hidden
      refine ⟨some (result,tag),t,?_,⟨fun _ _ => rfl,le_rfl⟩,
        (nextRead w u advance (.inl rfl)).1,keep,fun h => h.resolve_right (fun ne => ne rfl)⟩
      change observed q _ u
      unfold observed
      rw [show cachedNext (roundGen diff s.world.round) false = some head from alloc]
      exact ⟨run,err,rfl,rfl,by simp [visible]; rfl⟩
    | true =>
      have passed := visibleStage gated cb visible
      obtain ⟨buf,enc,checked⟩ := acceptedEncoding q.inner q.codec passed
      have sameBody : body = buf := by change encoded = some buf at enc; simp [body,enc]
      rw [← sameBody] at checked
      obtain ⟨final,steps,_⟩ := emittedParts store q.blocks s.image.base.bytes head p os edits gate passed
      have reads := computedReads q.d q.blocks s.image.base.bytes q.success head p os edits
      let fs : Inodes := ⟨q.bad,s.image.base.bytes,s.image.base.bytes,fun _ _ => rfl⟩
      have bound (row : List Nat) (distinct : row.Nodup) :
          2 * (row.map (fun j => q.bad.contains j)).count true < (width store.five).val :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 2 (inodeBound fs row distinct)) q.minority
      have budget := fun i (hi : i < edits.length) =>
        bound _ (distinctRows (d := store) (b := q.blocks) (initial := s.image.base.bytes) steps (fun _ _ => rfl) reads i (Nat.zero_le _) (by simpa using hi))
      let ids := fun j => q.blocks.floor + 5*edits.length + j
      have unique : ((List.range (width store.five).val).map ids).Nodup :=
        List.Nodup.map_on (fun i _ j _ => Nat.add_left_cancel) List.nodup_range
      have mb := bound _ unique
      rw [List.map_map] at mb
      obtain ⟨next,be,_,_,_,_,done,reboot,_,_,img,_,_,_,_,stable,above,refresh,rows⟩ :=
        handoff w.history s.image head q.bytes store alloc q.policy q.ghost q.limit
          (b := q.blocks) fresh steps reads q.bad q.damage q.fault budget mb
          q.digest body q.attempt gated result q.inner checked plain q.kept q.removed visible
      let u : World diff := ⟨_,next,_,reboot⟩
      let t : Backed diff := ⟨u,img⟩
      refine ⟨some (result,tag),t,?_,⟨stable,le_trans above (Nat.le_add_right _ _)⟩,
        (nextRead w u advance (.inr done)).1,fun _ => refresh,fun _ => rows (fun i hi =>
          distinctRows (d := store) (b := q.blocks) (initial := s.image.base.bytes) steps
            (fun _ _ => rfl) reads i (Nat.zero_le _) (by simpa using hi))⟩
      change observed q _ u
      unfold observed
      rw [show cachedNext (roundGen diff s.world.round) false = some head from alloc]
      exact ⟨run,err,rfl,rfl,by simpa [visible] using be⟩

theorem physicalStepFresh (s : Backed diff) (input : Input s) :
    ∃ event t, observed input.toRequest event t.world ∧ ExtendsDisk s t ∧
      Reach (machine diff) (point s.world) (point t.world) ∧
      (Renewable s ∨ t.world.round.head ≠ s.world.round.head → Renewable t) := by
  obtain ⟨e,t,hit,ext,path,renew,_⟩ := physicalStepRows s input
  exact ⟨e,t,hit,ext,path,renew⟩

theorem physicalStep (s : Backed diff) (input : Input s) :
    ∃ event t, observed input.toRequest event t.world ∧ ExtendsDisk s t ∧
      Reach (machine diff) (point s.world) (point t.world) := by
  obtain ⟨e,t,hit,ext,path,_⟩ := physicalStepFresh s input
  exact ⟨e,t,hit,ext,path⟩

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
