import ReplicaRenewable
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

structure FaultEpoch where
  mask : List Nat
  damage : PartKey → ReplicaSize.Row
  fault : Nat → ReplicaSize.Row

def admissible (s : Backed diff) (e : FaultEpoch) : Prop :=
  withinBudget s.image.base s.world.round e.mask ∧
  2 * localFaults (snapshotOf s.image.base e.mask) s.image.src.first s.world.round.store.five <
    (width s.world.round.store.five).val

def epochRead (s : Backed diff) (e : FaultEpoch) (t : Backed diff) : Prop :=
  let img := s.image
  let r := s.world.round
  let rows := manifestResponse img.base img.src.first e.mask e.fault
  t.world.round.files = folderFiles (withManifest img.base rows).folder img.base.path
    (snapshotOf img.base e.mask) r.store.five r.plan.parts.length e.damage ∧
  (∃ (len : Word) (size : Size) (slots : ReplicaVote.Slots),
    len.val = size.val ∧
    slots.val = ((List.range (width r.store.five).val).map rows).map (ReplicaSize.gated len) ∧
    t.world.round.vote.slots = exactSlots size slots) ∧
  readsImage t.world r.bytes ∧ Renewable t ∧
  t.image.base.bytes = img.base.bytes ∧ footprint t.image = footprint img ∧
  t.world.generations = s.world.generations ∧ t.world.last = s.world.last ∧
  roundGen diff t.world.round = roundGen diff r ∧ t.world.round.bytes = r.bytes ∧
  (∀ next, admissible t next ↔ admissible s next)

theorem reobserveRows {s : Backed diff} (ready : Renewable s) (e : FaultEpoch)
    (small : admissible s e) : ∃ t, epochRead s e t ∧ (independentSlots s → independentSlots t) := by
  let img := s.image
  let r := s.world.round
  let rows := manifestResponse img.base img.src.first e.mask e.fault
  obtain ⟨g,v,len,size,slots,files,_,policy,sz,io,actual,renew,_,_⟩ :=
    sharedRecovery ready img.src e.mask e.fault e.damage small.1 small.2
  let next := revote (observeRound img.base r e.mask e.damage) rows v
  let base := withManifest img.base rows
  let src : ManifestSource diff next base :=
    { img.src with writes := img.src.writes }
  let disk : DiskImage diff next := ⟨base,src,renew.1,img.below⟩
  let w : World diff := ⟨_,next,_,refreshCurrent renew⟩
  let t : Backed diff := ⟨w,disk⟩
  exact ⟨t,⟨files,⟨len,size,slots,sz,io,actual⟩,imageOf w,renew,rfl,rfl,rfl,rfl,rfl,rfl,
    fun _ => Iff.rfl⟩,fun h => h⟩

theorem reobserveImage {s : Backed diff} (ready : Renewable s) (e : FaultEpoch)
    (small : admissible s e) : ∃ t, epochRead s e t := by
  obtain ⟨t,one,_⟩ := reobserveRows ready e small
  exact ⟨t,one⟩

inductive Epochs : Backed diff → List FaultEpoch → Backed diff → Prop where
  | nil (s) : Epochs s [] s
  | cons {s t u e es} (one : epochRead s e t) (rest : Epochs t es u) :
      Epochs s (e::es) u

theorem repeatedEpochs {s : Backed diff} (ready : Renewable s) (es : List FaultEpoch)
    (okMasks : ∀ e ∈ es, admissible s e) : ∃ t, Epochs s es t := by
  induction es generalizing s with
  | nil => exact ⟨s,.nil s⟩
  | cons e es ih =>
    obtain ⟨t,one⟩ := reobserveImage ready e (okMasks _ List.mem_cons_self)
    have copy := one
    obtain ⟨_,_,_,fresh,_,_,_,_,_,_,same⟩ := copy
    obtain ⟨u,rest⟩ := ih fresh (fun x hx => (same x).mpr (okMasks _ (List.mem_cons_of_mem _ hx)))
    exact ⟨u,.cons one rest⟩

theorem epochsStable {s t : Backed diff} {es} (run : Epochs s es t) :
    t.image.base.bytes = s.image.base.bytes ∧ footprint t.image = footprint s.image ∧
    t.world.generations = s.world.generations ∧ t.world.last = s.world.last ∧
    roundGen diff t.world.round = roundGen diff s.world.round ∧
    t.world.round.bytes = s.world.round.bytes ∧ readsImage t.world s.world.round.bytes := by
  induction run with
  | nil s => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,imageOf _⟩
  | cons one _ ih =>
    obtain ⟨_,_,_,_,disk,ids,gens,last,g,b,_⟩ := one
    obtain ⟨d,i,gs,l,h,bs,read⟩ := ih
    exact ⟨d.trans disk,i.trans ids,gs.trans gens,l.trans last,h.trans g,bs.trans b,b ▸ read⟩

theorem singletonEpoch (s : Backed diff) (pos : 0 < s.image.src.first)
    (damage : PartKey → ReplicaSize.Row) (fault : Nat → ReplicaSize.Row) (j : Nat) :
    admissible s ⟨[s.image.src.first+j],damage,fault⟩ := by
  constructor
  · have empty : withinBudget s.image.base s.world.round [] := by
      intro i hi
      have zero (xs : List Nat) : (xs.map (snapshotOf s.image.base []).mark).count true = 0 := by
        induction xs with
        | nil => rfl
        | cons x xs ih => simp [Inodes.mark,snapshotOf] at ih ⊢; exact ih
      rw [zero]
      cases s.world.round.store.five <;> decide
    have h := partsSame s.image [] [s.image.src.first+j] pos empty
    simpa [spliceBad] using h
  · let fs := snapshotOf s.image.base [s.image.src.first+j]
    have b := inodeBound fs ((List.range (width s.world.round.store.five).val).map
      (fun i => s.image.src.first + i)) (List.Nodup.map_on (fun i _ k _ => Nat.add_left_cancel) List.nodup_range)
    rw [List.map_map] at b
    change localFaults fs s.image.src.first s.world.round.store.five ≤ 1 at b
    refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 b) ?_
    cases s.world.round.store.five <;> decide

theorem twoEpochs (s : Backed diff) (ready : Renewable s) (pos : 0 < s.image.src.first)
    (damage : PartKey → ReplicaSize.Row) (fault : Nat → ReplicaSize.Row) :
    ∃ t, Epochs s [⟨[s.image.src.first],damage,fault⟩,
      ⟨[s.image.src.first+1],damage,fault⟩] t := by
  apply repeatedEpochs ready
  intro e mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact singletonEpoch s pos damage fault 0
  · exact singletonEpoch s pos damage fault 1

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
