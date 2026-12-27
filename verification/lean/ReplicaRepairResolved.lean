import ReplicaRepairFaults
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

theorem endpointCharacterization (s : Backed diff) (d : Medium) :
    endpointBudget s d ↔ ∃ a xs, Agrees s.image a ∧ damageBudget s xs ∧ overwrite a xs = d := by
  constructor
  · intro h
    exact ⟨_,_,restoredAgrees s d,h,finalReplay s d⟩
  · rintro ⟨a,xs,agree,bound,eq⟩
    apply admissibleSub _ bound
    change (finalEdits s d).map Prod.fst ⊆ xs.map Prod.fst
    rw [finalSupport]
    exact minimalSupport agree eq

theorem replayBudget {s v : Damaged diff} {ps rs bs} (run : MaintenanceRun s ps rs bs v) :
    endpointBudget s.origin (overwrite s.disk bs.flatten) ↔ endpointBudget s.origin v.disk := by
  have sub : ∀ k ∈ footprint s.origin.image, v.disk k = overwrite s.disk bs.flatten k := by
    intro k hk
    apply (maintenanceInvariant run).2.2.2.1 k
    unfold DiskImage.ceiling
    rcases (footprintSpec s.origin.image k).mp hk with
      ⟨i,hi,j,hj,file,hit,rfl⟩|⟨j,hj,rfl⟩
    · exact lt_of_lt_of_le (s.origin.image.below i hi j hj file hit) (Nat.le_add_right _ _)
    · omega
  have same (k : Nat) : k ∈ changedIds s.origin v.disk ↔
      k ∈ changedIds s.origin (overwrite s.disk bs.flatten) := by
    rw [changedIff,changedIff]
    by_cases h : k ∈ footprint s.origin.image
    · rw [sub k h]
    · simp [h]
  exact ⟨fun h => budgetShrinks h (fun k hk => (same k).mp hk),
    fun h => budgetShrinks h (fun k hk => (same k).mpr hk)⟩

theorem maintenanceCut {s v : Damaged diff} {ps rs bs} (run : MaintenanceRun s ps rs bs v)
    (n : Nat) :
    ∃ u rs₁ rs₂ bs₁ bs₂, rs = rs₁ ++ rs₂ ∧ bs = bs₁ ++ bs₂ ∧
      MaintenanceRun s (ps.take n) rs₁ bs₁ u ∧ MaintenanceRun u (ps.drop n) rs₂ bs₂ v := by
  induction run generalizing n with
  | nil => exact ⟨_,[],[],[],[],rfl,rfl,by simp; exact .nil,by simp; exact .nil⟩
  | repair cmd step tail ih =>
    cases n with
    | zero => exact ⟨_,[],_,[],_,rfl,rfl,.nil,.repair cmd step tail⟩
    | succ n =>
      obtain ⟨u,a,b,c,d,rfl,rfl,left,right⟩ := ih n
      exact ⟨u,_::a,b,c,d,rfl,rfl,.repair cmd step left,right⟩
  | damage cmd tail ih =>
    cases n with
    | zero => exact ⟨_,[],_,[],_,rfl,rfl,.nil,.damage cmd tail⟩
    | succ n =>
      obtain ⟨u,a,b,c,d,rfl,rfl,left,right⟩ := ih n
      exact ⟨u,a,b,_::c,d,rfl,rfl,.damage cmd left,right⟩

theorem resolvedCut {s v : Damaged diff} {ps rs bs} (run : MaintenanceRun s ps rs bs v)
    (n : Nat) :
    ∃ u rs₁ rs₂ bs₁ bs₂, rs = rs₁ ++ rs₂ ∧ bs = bs₁ ++ bs₂ ∧
      MaintenanceRun s (ps.take n) rs₁ bs₁ u ∧ MaintenanceRun u (ps.drop n) rs₂ bs₂ v ∧
      readsImage u.recovered s.origin.world.round.bytes ∧
      AG (machine diff) (point u.recovered) (guarantee (machine diff) (version s.recovered)) ∧
      (endpointBudget s.origin (overwrite s.disk bs₁.flatten) → pinRead s.origin u.disk) := by
  obtain ⟨u,a,b,c,d,r,t,left,right⟩ := maintenanceCut run n
  obtain ⟨_,_,reading,ctl⟩ := maintenanceCTL left 0 (Nat.zero_le _)
  exact ⟨u,a,b,c,d,r,t,left,right,reading,ctl,
    fun h => endpointPin s.ready _ ((replayBudget left).mp h)⟩

theorem interruptedDamage {s u : Damaged diff} {ps rs bs}
    (run : MaintenanceRun s ps rs bs u) (xs : List ByteFault)
    (bound : damageBudget u.origin (u.edits ++ xs)) (k : Nat) :
    ∃ t : Damaged diff, t.disk = overwrite u.disk (xs.take k) ∧
      readsImage t.recovered s.origin.world.round.bytes ∧
      AG (machine diff) (point t.recovered) (guarantee (machine diff) (version s.recovered)) ∧
      (endpointBudget s.origin t.disk → pinRead s.origin t.disk) := by
  have small : damageBudget u.origin (u.edits ++ xs.take k) := by
    apply admissibleSub _ bound
    intro i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    exact List.mem_map.mpr ⟨x,List.mem_append.mpr
      ((List.mem_append.mp hx).imp_right List.mem_of_mem_take),rfl⟩
  obtain ⟨disk,step,reading⟩ := damageMoreSpec u (xs.take k) small
  obtain ⟨_,_,_,_,bytes,mon⟩ := maintenanceInvariant run
  rw [bytes,(recoverySpec s).2.2.2.2.2.2.1] at reading
  exact ⟨_,disk,reading,(mon.trans step).ctl,endpointPin s.ready _⟩

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
