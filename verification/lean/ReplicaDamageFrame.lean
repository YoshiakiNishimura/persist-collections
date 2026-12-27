import ReplicaDamageTrace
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

theorem replayAt {a b : Nat → ReplicaVote.Item} {k} (eq : a k = b k)
    (xs : List ByteFault) : overwrite a xs k = overwrite b xs k := by
  induction xs generalizing a b with
  | nil => exact eq
  | cons x xs ih =>
    apply ih
    by_cases h : k = x.1
    · simp [h]
    · simp [Function.update_of_ne h,eq]

theorem stepFrameD {s t : Damaged diff} {c xs} (h : performs s t c xs) :
    s.origin.image.ceiling ≤ t.origin.image.ceiling ∧
    ∀ k, k < s.origin.image.ceiling → t.disk k = overwrite s.disk xs k := by
  cases c with
  | corrupt ys b =>
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨le_rfl,fun k _ => congrFun (damageMoreSpec s _ b).1 k⟩
  | publish a =>
    obtain ⟨rfl,e,w,_,_,post⟩ := h
    split at post
    · exact ⟨le_trans post.2.2.2.1 (Nat.le_add_right _ _),post.2.2.2.2⟩
    · rw [post.1]
      exact ⟨le_rfl,fun _ _ => rfl⟩

theorem traceFrameD {s t : Damaged diff} {ps log} (r : DRun s ps log t) :
    s.origin.image.ceiling ≤ t.origin.image.ceiling ∧
    ∀ k, k < s.origin.image.ceiling →
      t.disk k = overwrite s.disk (log.map Prod.fst).flatten k := by
  induction r with
  | nil => exact ⟨le_rfl,fun _ _ => rfl⟩
  | cons hit _ ih =>
    obtain ⟨up,frame⟩ := stepFrameD hit
    refine ⟨le_trans up ih.1,?_⟩
    intro k hk
    rw [ih.2 k (lt_of_lt_of_le hk up)]
    simp only [List.map_cons,List.flatten_cons,overwrite,List.foldl_append]
    exact replayAt (frame k hk) _

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
