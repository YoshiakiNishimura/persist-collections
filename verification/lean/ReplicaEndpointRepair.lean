import ReplicaRowScope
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

abbrev Medium := Nat → ReplicaVote.Item

def changedIds (s : Backed diff) (d : Medium) :=
  (footprint s.image).dedup.filter (fun k => decide (d k ≠ s.image.base.bytes k))

def finalEdits (s : Backed diff) (d : Medium) : List ByteFault :=
  (changedIds s d).map (fun k => (k,d k))

def restored (s : Backed diff) (d : Medium) : Medium :=
  fun k => if k ∈ footprint s.image then s.image.base.bytes k else d k

theorem restoredAgrees (s : Backed diff) (d : Medium) : Agrees s.image (restored s d) :=
  fun _ hk => ite_eq_left hk

theorem copyIds (a d : Medium) (ids : List Nat)
    (outside : ∀ k, k ∉ ids → a k = d k) :
    overwrite a (ids.map (fun k => (k,d k))) = d := by
  induction ids generalizing a with
  | nil => exact funext (fun k => outside k (by simp))
  | cons i ids ih =>
    apply ih
    intro k hk
    by_cases eq : k = i
    · simp [eq]
    · simp only [Function.update_of_ne eq]
      exact outside k (by simp [eq,hk])

theorem finalReplay (s : Backed diff) (d : Medium) :
    overwrite (restored s d) (finalEdits s d) = d := by
  apply copyIds
  intro k hk
  unfold restored
  split
  · rename_i mem
    by_contra ne
    exact hk (List.mem_filter.mpr ⟨List.mem_dedup.mpr mem,decide_eq_true (Ne.symm ne)⟩)
  · rfl

theorem finalSupport (s : Backed diff) (d : Medium) :
    (finalEdits s d).map Prod.fst = changedIds s d := by
  simp [finalEdits,Function.comp_def]

theorem minimalSupport {s : Backed diff} {a d : Medium} {xs : List ByteFault}
    (agree : Agrees s.image a) (run : overwrite a xs = d) :
    changedIds s d ⊆ xs.map Prod.fst := by
  intro k hk
  obtain ⟨mem,ne⟩ := List.mem_filter.mp hk
  by_contra outside
  apply of_decide_eq_true ne
  rw [← run,untouched a xs k outside,agree k (List.mem_dedup.mp mem)]

theorem endpointPin {s : Backed diff} (ready : Renewable s) (d : Medium)
    (bound : damageBudget s (finalEdits s d)) : pinRead s d := by
  have read := damagedPin ready (restoredAgrees s d) _ bound
  rwa [finalReplay] at read

theorem endpointDistinct {s : Backed diff} (ready : robust s) (d : Medium)
    (bound : (changedIds s d).length ≤ lossLimit s) : pinRead s d := by
  have nd : (changedIds s d).Nodup := (List.nodup_dedup _).filter _
  have small : damageCost (finalEdits s d) ≤ lossLimit s := by
    rwa [damageCost,finalSupport,List.dedup_eq_self.mpr nd]
  have read := survivesLimit ready (restoredAgrees s d) small
  rwa [finalReplay] at read

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
