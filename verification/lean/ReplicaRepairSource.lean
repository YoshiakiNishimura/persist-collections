import ReplicaRepairCuts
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

def changedMark (s : Backed diff) (d : Medium) :=
  (snapshotOf s.image.base (changedIds s d)).mark

theorem rowCoverage (s : Backed diff) (d : Medium) (ids : List Nat) (p : Payload)
    (inside : ids ⊆ footprint s.image)
    (uniform : ∀ k ∈ ids, value (s.image.base.bytes k) = some p) :
    ids.length ≤ (ids.map (changedMark s d)).count true +
      ((ids.map d).map value).count (some p) := by
  induction ids with
  | nil => simp
  | cons k ids ih =>
    have h := ih (fun _ mem => inside (List.mem_cons_of_mem _ mem))
      (fun i mem => uniform i (List.mem_cons_of_mem _ mem))
    simp only [List.length_cons,List.map_cons,List.count_cons]
    by_cases bad : k ∈ changedIds s d
    · have yes : changedMark s d k = true := decide_eq_true bad
      simp only [yes,beq_self_eq_true,ite_true]
      omega
    · have eq : d k = s.image.base.bytes k := by
        by_contra ne
        exact bad ((changedIff s d k).mpr ⟨inside (by simp),ne⟩)
      rw [eq,uniform k (by simp)]
      simp only [beq_self_eq_true,ite_true]
      omega

theorem rowWinner (s : Backed diff) (d : Medium) (ids : List Nat) (p : Payload)
    (inside : ids ⊆ footprint s.image)
    (uniform : ∀ k ∈ ids, value (s.image.base.bytes k) = some p)
    (size : ids.length = (width s.world.round.store.five).val)
    (low : 2 * (ids.map (changedMark s d)).count true < ids.length)
    (slots : ReplicaVote.Slots) (input : slots.val = ids.map d) :
    ∃ out, replica.majority slots s.world.round.store.five = ok out ∧
      lookup slots out = some p := by
  obtain ⟨out,run,eq⟩ := exactSelect slots s.world.round.store.five
  refine ⟨out,run,eq.trans ?_⟩
  have cov := rowCoverage s d ids p inside uniform
  have odd := oddWidthD s.world.round.store.five
  rw [input,odd]
  apply Replication.majority
  · simp only [List.length_map]; omega
  · simp only [List.length_map]; omega

theorem repairFromRow (s : Backed diff) (d : Medium) (ids : List Nat) (p : Payload)
    (inside : ids ⊆ footprint s.image)
    (uniform : ∀ k ∈ ids, value (s.image.base.bytes k) = some p)
    (size : ids.length = (width s.world.round.store.five).val)
    (low : 2 * (ids.map (changedMark s d)).count true < ids.length)
    (slots : ReplicaVote.Slots) (input : slots.val = ids.map d) :
    ∃ i : ReplicaVote.Index, replica.majority slots s.world.round.store.five = ok (some i) ∧
      ∃ item, slots.val[i.val]? = some item ∧
        ∀ k ∈ ids, item = s.image.base.bytes k := by
  obtain ⟨out,run,win⟩ := rowWinner s d ids p inside uniform size low slots input
  cases out with
  | none => contradiction
  | some i =>
    refine ⟨i,run,?_⟩
    simp only [lookup,Option.bind_some] at win
    cases get : slots.val[i.val]? with
    | none => simp [get] at win
    | some item =>
      refine ⟨item,rfl,?_⟩
      intro k hk
      have eq : value item = value (s.image.base.bytes k) := by
        rw [uniform k hk]
        simpa [get] using win
      cases item <;> cases e : s.image.base.bytes k <;> simp [e,value,rawInj] at eq ⊢
      rename_i x y
      cases x; cases y; simp only [alloc.vec.Vec.mk.injEq]
      apply Slice.ext
      exact eq

theorem safeSource (s : Backed diff) (d : Medium) (ids : List Nat) (p : Payload)
    (inside : ids ⊆ footprint s.image)
    (uniform : ∀ k ∈ ids, value (s.image.base.bytes k) = some p)
    (size : ids.length = (width s.world.round.store.five).val)
    (low : 2 * (ids.map (changedMark s d)).count true < ids.length)
    (slots : ReplicaVote.Slots) (input : slots.val = ids.map d) :
    ∃ (i : ReplicaVote.Index) (src : Nat),
      replica.majority slots s.world.round.store.five = ok (some i) ∧
      ids[i.val]? = some src ∧ src ∉ changedIds s d ∧
      ∀ k ∈ ids, d src = s.image.base.bytes k := by
  obtain ⟨i,run,item,get,eq⟩ := repairFromRow s d ids p inside uniform size low slots input
  rw [input,List.getElem?_map] at get
  obtain ⟨src,hit,rfl⟩ := Option.map_eq_some_iff.mp get
  refine ⟨i,src,run,hit,?_,eq⟩
  intro bad
  exact ((changedIff s d src).mp bad).2 (eq src (List.mem_of_getElem? hit))

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
