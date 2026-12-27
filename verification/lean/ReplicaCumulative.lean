import ReplicaInterleaved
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

theorem countMono (base : PartBacking) {a b : List Nat} (sub : a ⊆ b) (ids : List Nat) :
    (ids.map (snapshotOf base a).mark).count true ≤
      (ids.map (snapshotOf base b).mark).count true := by
  induction ids with
  | nil => exact Nat.le_refl _
  | cons i ids ih =>
    by_cases ha : i ∈ a
    · have hb := sub ha
      simp only [List.map_cons,List.count_cons]
      simp [snapshotOf,Inodes.mark,ha,hb] at ih ⊢
      exact ih
    · by_cases hb : i ∈ b <;>
        simp [snapshotOf,Inodes.mark,ha,hb] at ih ⊢ <;> omega

theorem admissibleSub {s : Backed diff} {a b : FaultEpoch} (sub : a.mask ⊆ b.mask)
    (budget : admissible s b) : admissible s a := by
  constructor
  · intro i hi
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (countMono _ sub _)) (budget.1 i hi)
  · have bound := countMono s.image.base sub
      ((List.range (width s.world.round.store.five).val).map (fun j => s.image.src.first+j))
    rw [List.map_map,List.map_map] at bound
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 bound) budget.2

def accumulate (start : FaultEpoch) : List (List Nat) → List FaultEpoch
  | [] => []
  | faults::more =>
    let next := {start with mask := start.mask ++ faults}
    next :: accumulate next more

def finalMask (start : FaultEpoch) (batches : List (List Nat)) :=
  {start with mask := start.mask ++ batches.flatten}

theorem cumulativeBounds (start : FaultEpoch) (batches : List (List Nat)) :
    ∀ e ∈ accumulate start batches, start.mask ⊆ e.mask ∧
      e.mask ⊆ (finalMask start batches).mask ∧ e.damage = start.damage ∧ e.fault = start.fault := by
  induction batches generalizing start with
  | nil => simp [accumulate]
  | cons batch rest ih =>
    intro e mem
    let next := {start with mask := start.mask ++ batch}
    have first : start.mask ⊆ next.mask := List.subset_append_left _ _
    have eq : finalMask start (batch::rest) = finalMask next rest := by
      simp [finalMask,next]
    rw [eq]
    rcases List.mem_cons.mp mem with rfl|tail
    · exact ⟨first,List.subset_append_left _ _,rfl,rfl⟩
    · obtain ⟨lo,hi,d,f⟩ := ih next e tail
      exact ⟨List.Subset.trans first lo,hi,d,f⟩

theorem duplicateNeutral (s : Backed diff) (e : FaultEpoch) (i : Nat) (hit : i ∈ e.mask) :
    admissible s {e with mask := i::e.mask} ↔ admissible s e := by
  constructor
  · exact admissibleSub (fun _ h => List.mem_cons_of_mem _ h)
  · apply admissibleSub
    intro n h
    rcases List.mem_cons.mp h with rfl|mem
    · exact hit
    · exact mem

theorem accumulateAppend (start : FaultEpoch) (a b : List (List Nat)) :
    accumulate start (a ++ b) =
      accumulate start a ++ accumulate (finalMask start a) b := by
  induction a generalizing start with
  | nil => simp [accumulate,finalMask]
  | cons x xs ih => simp [accumulate,ih,finalMask]

theorem cumulativeRecovery {s : Ledger diff} (ready : Renewable s.now) (start : FaultEpoch)
    (batches : List (List Nat)) (bound : admissible s.now (finalMask start batches)) :
    ∃ t, Epochs s.now (accumulate start batches) t ∧
      t.image.base.bytes = s.now.image.base.bytes ∧ footprint t.image = footprint s.now.image ∧
      readsImage t.world s.now.world.round.bytes := by
  have supported : ∀ e ∈ accumulate start batches, admissible s.now e :=
    fun e mem => admissibleSub (cumulativeBounds start batches e mem).2.1 bound
  obtain ⟨t,run⟩ := repeatedEpochs ready _ supported
  obtain ⟨disk,ids,_,_,_,_,read⟩ := epochsStable run
  exact ⟨t,run,disk,ids,read⟩

theorem repeatedLiveFault (s : Ledger diff) (ready : Renewable s.now)
    (pos : 0 < s.now.image.src.first) (damage : PartKey → ReplicaSize.Row)
    (fault : Nat → ReplicaSize.Row) :
    let i := s.now.image.src.first
    i ∈ footprint s.now.image ∧ ∃ t,
      Epochs s.now (accumulate ⟨[],damage,fault⟩ [[i],[i]]) t ∧
      i ∈ footprint t.image ∧ readsImage t.world s.now.world.round.bytes := by
  intro i
  have widthPos : 0 < (width s.now.world.round.store.five).val := by
    cases s.now.world.round.store.five <;> decide
  have mem : i ∈ footprint s.now.image := manifestMember s.now.image 0 widthPos
  have small : admissible s.now ⟨[i,i],damage,fault⟩ :=
    (duplicateNeutral s.now ⟨[i],damage,fault⟩ i List.mem_cons_self).mpr
      (singletonEpoch s.now pos damage fault 0)
  obtain ⟨t,run,_,eq,read⟩ := cumulativeRecovery ready ⟨[],damage,fault⟩ [[i],[i]] small
  exact ⟨mem,t,run,by rw [eq]; exact mem,read⟩

theorem everyCut {s : Ledger diff} (ready : Renewable s.now) (start : FaultEpoch)
    (batches : List (List Nat)) (bound : admissible s.now (finalMask start batches)) (k : Nat) :
    ∃ t, Epochs s.now (accumulate start (batches.take k)) t ∧
      footprint t.image = footprint s.now.image ∧ readsImage t.world s.now.world.round.bytes ∧
      (∀ e ∈ accumulate (finalMask start (batches.take k)) (batches.drop k),
        (finalMask start (batches.take k)).mask ⊆ e.mask) := by
  have sub : (finalMask start (batches.take k)).mask ⊆ (finalMask start batches).mask := by
    have eq := congrArg List.flatten (List.take_append_drop k batches)
    rw [List.flatten_append] at eq
    simp only [finalMask]
    conv => rhs; rw [← eq,← List.append_assoc]
    exact List.subset_append_left _ _
  obtain ⟨t,run,_,same,read⟩ := cumulativeRecovery ready start (batches.take k)
    (admissibleSub sub bound)
  exact ⟨t,run,same,read,fun e h => (cumulativeBounds _ _ e h).1⟩

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
