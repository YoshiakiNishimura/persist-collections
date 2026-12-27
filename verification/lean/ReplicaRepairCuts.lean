import ReplicaEndpointRepair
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

def repairItems (s : Backed diff) (ids : List Nat) : List ByteFault :=
  ids.map (fun k => (k,s.image.base.bytes k))

theorem repairAt (s : Backed diff) (d : Medium) (ids : List Nat) (k : Nat) :
    overwrite d (repairItems s ids) k =
      if k ∈ ids then s.image.base.bytes k else d k := by
  induction ids generalizing d with
  | nil => simp [repairItems,overwrite]
  | cons i ids ih =>
    change overwrite (Function.update d i (s.image.base.bytes i)) (repairItems s ids) k = _
    rw [ih]
    by_cases eq : k = i
    · simp [eq]
    · simp [eq]

theorem changedIff (s : Backed diff) (d : Medium) (k : Nat) :
    k ∈ changedIds s d ↔ k ∈ footprint s.image ∧ d k ≠ s.image.base.bytes k := by
  simp [changedIds]

theorem remainingAfterRepair (s : Backed diff) (d : Medium) (ids : List Nat) (k : Nat) :
    k ∈ changedIds s (overwrite d (repairItems s ids)) ↔
      k ∈ changedIds s d ∧ k ∉ ids := by
  rw [changedIff,changedIff,repairAt]
  by_cases h : k ∈ ids <;> simp [h]

def endpointBudget (s : Backed diff) (d : Medium) := damageBudget s (finalEdits s d)

theorem budgetShrinks {s : Backed diff} {d e : Medium} (bound : endpointBudget s d)
    (sub : changedIds s e ⊆ changedIds s d) : endpointBudget s e := by
  apply admissibleSub _ bound
  change (finalEdits s e).map Prod.fst ⊆ (finalEdits s d).map Prod.fst
  rwa [finalSupport,finalSupport]

theorem repairCrash {s : Backed diff} (ready : Renewable s) {d : Medium}
    (bound : endpointBudget s d) (ids : List Nat) (n : Nat) (torn : List ByteFault)
    (target : torn.map Prod.fst ⊆ changedIds s d) :
    let e := overwrite (overwrite d (repairItems s (ids.take n))) torn
    endpointBudget s e ∧ pinRead s e := by
  intro e
  have sub : changedIds s e ⊆ changedIds s d := by
    intro k hk
    by_cases touched : k ∈ torn.map Prod.fst
    · exact target touched
    · obtain ⟨mem,ne⟩ := (changedIff _ _ _).mp hk
      unfold e at ne
      rw [untouched _ _ k touched] at ne
      exact ((remainingAfterRepair s d (ids.take n) k).mp
        ((changedIff _ _ _).mpr ⟨mem,ne⟩)).1
  have b := budgetShrinks bound sub
  exact ⟨b,endpointPin ready e b⟩

theorem completeRepair {s : Backed diff} (ready : Renewable s) (d : Medium)
    (ids : List Nat) (cover : changedIds s d ⊆ ids) :
    let e := overwrite d (repairItems s ids)
    Agrees s.image e ∧ pinRead s e := by
  intro e
  have stable : Agrees s.image e := by
    intro k hk
    by_contra ne
    obtain ⟨bad,missing⟩ := (remainingAfterRepair s d ids k).mp
      ((changedIff s e k).mpr ⟨hk,ne⟩)
    exact missing (cover bad)
  exact ⟨stable,damagedPin ready stable [] (cleanBudget s)⟩

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
