import ReplicaHeldSuffix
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

def rowScope (s : Backed diff) :=
  ((List.range s.world.round.plan.parts.length).flatMap
    (blockRow s.world.round.store.five s.image.base.folder.parts s.image.base.path)) ++
  manifestIds s.image.src.first (width s.world.round.store.five).val

def scopedFaults (s : Backed diff) (xs : List ByteFault) :=
  xs.filter (fun x => decide (x.1 ∈ rowScope s))

theorem scopeMarks (s : Backed diff) (xs : List ByteFault) (ids : List Nat)
    (inside : ids ⊆ rowScope s) :
    ids.map (snapshotOf s.image.base ((scopedFaults s xs).map Prod.fst)).mark =
    ids.map (snapshotOf s.image.base (xs.map Prod.fst)).mark := by
  apply List.map_congr_left
  intro k hk
  have iff : k ∈ (scopedFaults s xs).map Prod.fst ↔ k ∈ xs.map Prod.fst := by
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      exact List.mem_map.mpr ⟨x,(List.mem_filter.mp hx).1,rfl⟩
    · intro h
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      exact List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨hx,decide_eq_true (inside hk)⟩,rfl⟩
  apply Bool.eq_iff_iff.mpr
  exact decide_eq_true_iff.trans (iff.trans decide_eq_true_iff.symm)

theorem scopeBudget (s : Backed diff) (xs : List ByteFault) :
    damageBudget s (scopedFaults s xs) ↔ damageBudget s xs := by
  have part (i : Nat) (hi : i < s.world.round.plan.parts.length) :=
    scopeMarks s xs (blockRow s.world.round.store.five s.image.base.folder.parts s.image.base.path i)
      (fun _ hk => List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,hk⟩)))
  have head := scopeMarks s xs (manifestIds s.image.src.first (width s.world.round.store.five).val)
      (fun _ hk => List.mem_append.mpr (.inr hk))
  simp only [manifestIds,List.map_map,Function.comp_def] at head
  unfold damageBudget admissible withinBudget localFaults diskFault
  apply and_congr
  · apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    rw [part i hi]
  · rw [head]

theorem scopedPin {s t : Damaged diff} {ps log} (r : DRun s ps log t)
    (rows : independentSlots s.origin)
    (bound : damageCost (scopedFaults s.origin
      (belowEdits s.origin.image.ceiling (historyD s log))) ≤ lossLimit s.origin) :
    pinRead s.origin t.disk := by
  apply lifetimePin r
  apply (scopeBudget _ _).mp
  apply distinctEnough rows
  unfold damageCost lossLimit historyD at bound
  unfold distinctBudget
  have odd := oddWidthD s.origin.world.round.store.five
  omega

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
