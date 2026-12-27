import ReplicaLifetimePin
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

abbrev Batches (d : Bool) := List (List ByteFault × Damaged d)

def historyD (s : Damaged diff) (log : Batches diff) :=
  s.edits ++ (log.map Prod.fst).flatten

theorem cutD {s t : Damaged diff} {ps log} (r : DRun s ps log t)
    (pre rest : Batches diff) (eq : log = pre ++ rest) :
    ∃ u qs, DRun s qs pre u ∧ DRun u (ps.drop pre.length) rest t := by
  induction pre generalizing s ps log with
  | nil => subst log; exact ⟨s,[],.nil,r⟩
  | cons a pre ih =>
    cases r with
    | nil => simp at eq
    | cons hit tail =>
      obtain ⟨rfl,e⟩ := List.cons.inj eq
      obtain ⟨u,qs,left,right⟩ := ih tail e
      exact ⟨u,_,.cons hit left,right⟩

theorem pinDuring {s u : Damaged diff} {qs pre} (prefixRun : DRun s qs pre u)
    (extra : List ByteFault) {all : List ByteFault}
    (sub : (historyD s pre ++ extra).map Prod.fst ⊆ all.map Prod.fst)
    (budget : damageBudget s.origin (belowEdits s.origin.image.ceiling all)) :
    pinRead s.origin (overwrite u.disk extra) := by
  let n := s.origin.image.ceiling
  let xs := historyD s pre ++ extra
  have bound : damageBudget s.origin (belowEdits n xs) := by
    apply admissibleSub _ budget
    intro k hk
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hk
    obtain ⟨mem,lt⟩ := List.mem_filter.mp hx
    obtain ⟨y,hy,ey⟩ := List.mem_map.mp (sub (List.mem_map.mpr ⟨x,mem,rfl⟩))
    exact List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨hy,by simpa [ey] using lt⟩,ey⟩
  let b := overwrite u.disk extra
  let a := s.origin.image.base.bytes
  have stable : Preserves s.origin.image (fun k => if k < n then a k else b k) :=
    fun k hk => ite_eq_left hk
  have read := damagedPin s.ready stable.agrees _ bound
  rw [overlayReplay] at read
  have eq : (fun k => if k < n then overwrite a xs k else b k) = b := by
    funext k
    split
    · rename_i hk
      simp only [xs,historyD,overwrite,List.foldl_append]
      exact (replayAt ((traceFrameD prefixRun).2 k hk) extra).symm
    · rfl
  rw [eq] at read
  exact read

theorem pinEveryCut {s t : Damaged diff} {ps log} (r : DRun s ps log t)
    (budget : damageBudget s.origin (belowEdits s.origin.image.ceiling (historyD s log)))
    (pre rest : Batches diff) (eq : log = pre ++ rest) :
    ∃ u qs, DRun s qs pre u ∧ DRun u (ps.drop pre.length) rest t ∧
      ∀ k, pinRead s.origin (overwrite u.disk ((rest.map Prod.fst).flatten.take k)) := by
  obtain ⟨u,qs,left,right⟩ := cutD r pre rest eq
  refine ⟨u,qs,left,right,fun k => pinDuring left _ ?_ budget⟩
  intro j hj
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hj
  refine List.mem_map.mpr ⟨x,?_,rfl⟩
  simp only [historyD,eq,List.map_append,List.flatten_append,← List.append_assoc]
  exact List.mem_append.mpr ((List.mem_append.mp hx).imp_right List.mem_of_mem_take)

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
