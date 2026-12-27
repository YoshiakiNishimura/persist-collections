import ReplicaDamageFrame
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

def belowEdits (n : Nat) (xs : List ByteFault) := xs.filter (fun x => decide (x.1 < n))

theorem overlayReplay (n : Nat) (a b : Nat → ReplicaVote.Item) (xs : List ByteFault) :
    overwrite (fun k => if k < n then a k else b k) (belowEdits n xs) =
      fun k => if k < n then overwrite a xs k else b k := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    have eq := ih (Function.update a x.1 x.2)
    by_cases h : x.1 < n
    · have same : Function.update (fun k => if k < n then a k else b k) x.1 x.2 =
          (fun k => if k < n then Function.update a x.1 x.2 k else b k) := by
        funext k
        by_cases e : k = x.1 <;> simp [e,h]
      simp only [belowEdits,List.filter_cons,h,decide_true,ite_true,overwrite,List.foldl_cons,same]
      exact eq
    · have same : (fun k => if k < n then a k else b k) =
          (fun k => if k < n then Function.update a x.1 x.2 k else b k) := by
        funext k
        by_cases e : k = x.1 <;> simp [e,h]
      simp only [belowEdits,List.filter_cons,h,decide_false,Bool.false_eq_true,ite_false]
      rw [same]
      exact eq

theorem lifetimePin {s t : Damaged diff} {ps log} (r : DRun s ps log t)
    (budget : damageBudget s.origin (belowEdits s.origin.image.ceiling
      (s.edits ++ (log.map Prod.fst).flatten))) : pinRead s.origin t.disk := by
  let disk := fun k => if k < s.origin.image.ceiling then s.origin.image.base.bytes k else t.disk k
  have stable : Preserves s.origin.image disk := fun k hk => ite_eq_left hk
  have read := damagedPin s.ready stable.agrees _ budget
  unfold disk at read
  rw [overlayReplay] at read
  have eq : (fun k => if k < s.origin.image.ceiling then
      overwrite s.origin.image.base.bytes (s.edits ++ (log.map Prod.fst).flatten) k
      else t.disk k) = t.disk := by
    funext k
    split
    · rename_i hk
      simp only [overwrite,List.foldl_append]
      exact ((traceFrameD r).2 k hk).symm
    · rfl
  rw [eq] at read
  exact read

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
