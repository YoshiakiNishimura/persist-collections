import ReplicaDamagedBytes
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

def mounted (s : Backed diff) {disk} (stable : Agrees s.image disk) : Backed diff :=
  ⟨s.world,carryLive s.image stable⟩

theorem mountedFresh {s : Backed diff} (ready : Renewable s) {disk}
    (stable : Agrees s.image disk) : Renewable (mounted s stable) := by
  refine ⟨(mounted s stable).image.backed,?_⟩
  intro mask damage small
  change CrashRounds diff s.world.generations
    (observeRound (replaceDisk s.image.base disk) s.world.round mask damage) s.world.last
  rw [observeLive s.image stable]
  exact ready.2 mask damage small

def pinRead (s : Backed diff) (disk : Nat → ReplicaVote.Item) : Prop :=
  let r := s.world.round
  let base := replaceDisk s.image.base disk
  let rows := fun j => diskRow base (s.image.src.first+j)
  let files := folderFiles (withManifest base rows).folder base.path (snapshotOf base [])
    r.store.five r.plan.parts.length (fun _ => (none,none))
  ∃ (g : Replication.Group Manifest r.plan) (v : Concrete g)
    (len : Word) (size : Size) (slots : ReplicaVote.Slots),
    v.five = r.store.five ∧ len.val = size.val ∧
    slots.val = ((List.range (width r.store.five).val).map rows).map (ReplicaSize.gated len) ∧
    v.slots = exactSlots size slots ∧ ReplicaVote.read v = ok (some r.plan) ∧
    ∀ ghost, readNamedFull files ghost v r.head diff r.store = ok (some (raw r.bytes.val))

theorem damagedPin {s : Backed diff} (ready : Renewable s) {disk}
    (stable : Agrees s.image disk) (edits : List ByteFault) (bound : damageBudget s edits) :
    pinRead s (overwrite disk edits) := by
  let t := mounted s stable
  let img := t.image
  let e := diskFault img.base img.src.first edits
  have small : admissible t e := bound
  obtain ⟨g,v,len,size,slots,files,voted,policy,sz,io,actual,_,_,read⟩ :=
    sharedRecovery (mountedFresh ready stable) img.src e.mask e.fault e.damage small.1 small.2
  have manifest := diskManifest img.base img.src.first edits
  change manifestResponse (mounted s stable).image.base img.src.first e.mask e.fault = _ at manifest
  rw [manifest] at io
  refine ⟨g,v,len,size,slots,policy,sz,io,actual,voted,?_⟩
  intro ghost
  have h := (read ghost).1
  rw [files,manifest] at h
  unfold folderFiles at h
  rw [diskParts img.base img.src.first edits] at h
  exact h

theorem sharedDamage {s t : Ledger diff} {actions log}
    (run : Execution s actions log t) (ready : Renewable t.now)
    (edits : List ByteFault) (bound : damageBudget t.now edits) (k : Nat) :
    ReaderSafe s t ∧ diskRead s.now.world.round.head t.now (edits.take k) ∧
    ∀ p ∈ s.readers, Renewable p.2 → damageBudget p.2 edits →
      pinRead p.2 (overwrite t.now.image.base.bytes (edits.take k)) := by
  obtain ⟨safe,read⟩ := everyDamageCut run ready edits bound k
  refine ⟨safe,read,?_⟩
  intro p hp fresh small
  exact damagedPin fresh (safe.2.2.1 p hp) _ (prefixBudget small k)

theorem pinnedAcrossMixed {s t : Ledger diff} {actions log}
    (run : MixedRun s actions log t) (edits : List ByteFault) (k : Nat) :
    ∀ p ∈ s.readers, Renewable p.2 → damageBudget p.2 edits →
      pinRead p.2 (overwrite t.now.image.base.bytes (edits.take k)) := by
  intro p hp fresh small
  exact damagedPin fresh ((interleavedCTL run).1.2.2.1 p hp) _ (prefixBudget small k)

def pinCurrent (s : Backed diff) : Ledger diff :=
  ⟨s,[],[⟨diff,s⟩],by
    intro p hp
    simp [tagged] at hp
    subst p
    exact ⟨fun _ _ => rfl,le_rfl⟩⟩

theorem liveSharedLoss (s : Backed diff) (ready : Renewable s) (pos : 0 < s.image.src.first) :
    let edits : List ByteFault := [(s.image.src.first,none)]
    s.image.src.first ∈ footprint s.image ∧
    overwrite s.image.base.bytes edits s.image.src.first = none ∧
    diskRead s.world.round.head s edits ∧ pinRead s (overwrite s.image.base.bytes edits) := by
  intro edits
  have widthPos : 0 < (width s.world.round.store.five).val := by
    cases s.world.round.store.five <;> decide
  let e := diskFault s.image.base s.image.src.first edits
  have small : damageBudget s edits := singletonEpoch s pos e.damage e.fault 0
  obtain ⟨_,read,pins⟩ := sharedDamage (.nil (pinCurrent s)) ready edits small 1
  exact ⟨manifestMember s.image 0 widthPos,by simp [edits,overwrite],read,
    pins ⟨diff,s⟩ List.mem_cons_self ready small⟩

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
