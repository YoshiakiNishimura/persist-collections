import ReplicaMixedDamage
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

-- A visible update reads its link candidates from the supplied byte map.
theorem visibleDisk {w : World diff} (q : Request w) {head result tag state}
    (alloc : cachedNext (roundGen diff w.round) false = some head)
    (run : execution q head = ok (result,state,tag))
    (visible : firstVisible q.kept result = true) :
    ∃ t : Backed diff, observed q (some (result,tag)) t.world ∧
      Reach (machine diff) (point w) (point t.world) ∧ robust t ∧
      t.world.round.bytes = q.bytes ∧ q.blocks.floor ≤ t.image.src.first ∧
      ∀ k, k < q.blocks.floor → t.image.base.bytes k = q.initial k := by
  let r := w.round
  let p := recoveredPrior w.history q.ghost
  let os := r.plan.parts.map Descriptor.origin
  let edits := stagedEdits w.history q.ghost q.bytes
  let store := computeLoads q.d q.blocks.old q.initial q.success head p os edits
  let x : Gen := (head,store.five,if diff then .diff else .log)
  let pre := generationHeader x
  let encoded := encodedRows q.encode store q.bytes head p os edits
  let body := encoded.getD q.bytes
  let gate := codecGate encoded q.device
  let gated := emitGate store head p os edits gate
  let other := checkedStage pre.len body.len (UScalar.ofNatCore vecLimit (by unfold vecLimit; scalar_tac)) gated
  let good := fun i => completed (q.attempt i) pre body (Array.to_slice (sealBytes q.digest pre body))
  have cb : replica.publish (fileCallbacks x other good)
      ((roundGen diff r,false),none) store.five = ok (result,state,tag) := run
  obtain ⟨cached,err⟩ := callbackSpec cb
  obtain ⟨plain,eq⟩ := barrierCacheRun cached
  subst state
  have advance := ackAdvance w.history x alloc result
  have passed := visibleStage gated cb visible
  obtain ⟨buf,enc,checked⟩ := acceptedEncoding q.inner q.codec passed
  have sameBody : body = buf := by change encoded = some buf at enc; simp [body,enc]
  rw [← sameBody] at checked
  obtain ⟨final,steps,_⟩ := emittedParts store q.blocks q.initial head p os edits gate passed
  have reads := computedReads q.d q.blocks q.initial q.success head p os edits
  let fs : Inodes := ⟨q.bad,q.initial,q.initial,fun _ _ => rfl⟩
  have bound (row : List Nat) (distinct : row.Nodup) :
      2 * (row.map (fun j => q.bad.contains j)).count true < (width store.five).val :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (inodeBound fs row distinct)) q.minority
  have budget := fun i (hi : i < edits.length) =>
    bound _ (distinctRows (d := store) (b := q.blocks) (initial := q.initial) steps (fun _ _ => rfl) reads i (Nat.zero_le _) (by simpa using hi))
  let ids := fun j => q.blocks.floor + 5*edits.length + j
  have unique : ((List.range (width store.five).val).map ids).Nodup :=
    List.Nodup.map_on (fun i _ j _ => Nat.add_left_cancel) List.nodup_range
  have mb := bound _ unique
  rw [List.map_map] at mb
  obtain ⟨next,be,_,_,_,_,done,reboot,_,_,⟨img,_,first,refresh,rows,stable⟩,_⟩ :=
    bootstrap w.history head q.bytes store alloc q.policy q.ghost q.limit
      (b := q.blocks) (start := beginStage q.initial) steps reads q.bad q.damage q.fault budget mb
      q.digest body q.attempt gated result q.inner checked plain q.kept q.removed visible
  let u : World diff := ⟨_,next,_,reboot⟩
  let t : Backed diff := ⟨u,img⟩
  refine ⟨t,?_,(nextRead w u advance (.inr done)).1,⟨refresh,rows ?_⟩,be,?_,stable⟩
  · unfold observed
    rw [alloc]
    exact ⟨run,err,rfl,rfl,by simpa [visible] using be⟩
  · intro i hi
    exact distinctRows (d := store) (b := q.blocks) (initial := q.initial) steps
      (fun _ _ => rfl) reads i (Nat.zero_le _) (by simpa using hi)
  · change q.blocks.floor ≤ img.src.first
    rw [first]
    exact Nat.le_add_right _ _

def damageWorld (s : Backed diff) (edits : List ByteFault) (w : World diff) : Prop :=
  let r := s.world.round
  let base := damagedBase s.image.base edits
  let rows := fun j => diskRow base (s.image.src.first+j)
  w.round.files = folderFiles (withManifest base rows).folder base.path (snapshotOf base [])
      r.store.five r.plan.parts.length (fun _ => (none,none)) ∧
  (∃ (len : Word) (size : Size) (slots : ReplicaVote.Slots),
    len.val = size.val ∧
    slots.val = ((List.range (width r.store.five).val).map rows).map (ReplicaSize.gated len) ∧
    w.round.vote.slots = exactSlots size slots) ∧
  w.generations = s.world.generations ∧ w.last = s.world.last ∧
  roundGen diff w.round = roundGen diff r ∧ w.round.plan = r.plan ∧
  w.round.bytes = r.bytes ∧ readsImage w r.bytes

theorem recoverDamaged (s : Backed diff) (ready : Renewable s) (edits : List ByteFault)
    (bound : damageBudget s edits) : ∃ w, damageWorld s edits w := by
  let img := s.image
  let e := diskFault img.base img.src.first edits
  obtain ⟨g,v,len,size,slots,files,_,policy,sz,io,actual,renew,_,_⟩ :=
    sharedRecovery ready img.src e.mask e.fault e.damage bound.1 bound.2
  let w : World diff := ⟨_,_,_,refreshCurrent renew⟩
  have manifest := diskManifest img.base img.src.first edits
  change manifestResponse s.image.base img.src.first e.mask e.fault = _ at manifest
  change w.round.files = _ at files
  rw [manifest] at io files
  unfold folderFiles at files
  rw [diskParts img.base img.src.first edits] at files
  exact ⟨w,files,⟨len,size,slots,sz,io,actual⟩,rfl,rfl,rfl,rfl,rfl,imageOf w⟩

def damagedRequest (s : Backed diff) (edits : List ByteFault)
    {w : World diff} (q : Request w) : Request w :=
  { q with initial := overwrite s.image.base.bytes edits }

theorem visibleAfterDamage (s : Backed diff) (ready : Renewable s) (edits : List ByteFault)
    (bound : damageBudget s edits) :
    ∃ w, damageWorld s edits w ∧ ∀ (q : Request w), s.image.ceiling ≤ q.blocks.floor →
      ∀ head result state tag, cachedNext (roundGen diff w.round) false = some head →
      execution (damagedRequest s edits q) head = ok (result,state,tag) →
      firstVisible q.kept result = true →
      ∃ t : Backed diff, observed (damagedRequest s edits q) (some (result,tag)) t.world ∧
        Reach (machine diff) (point w) (point t.world) ∧ robust t ∧
        t.world.round.bytes = q.bytes ∧ s.image.ceiling ≤ t.image.src.first ∧
        ∀ k, k < s.image.ceiling → t.image.base.bytes k = overwrite s.image.base.bytes edits k := by
  obtain ⟨w,hit⟩ := recoverDamaged s ready edits bound
  refine ⟨w,hit,?_⟩
  intro q floor head result state tag alloc run shown
  obtain ⟨t,event,path,valid,bytes,above,stable⟩ :=
    visibleDisk (damagedRequest s edits q) alloc run shown
  exact ⟨t,event,path,valid,bytes,le_trans floor above,
    fun k hk => stable k (lt_of_lt_of_le hk floor)⟩

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
