import RangeVisit

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.SearchStrategy
open Aeneas Aeneas.Std Result
open PersistCollections PersistCollections.BPlusTree PersistCollections.BPlusTree.Cow

/-- A logical mask specifies candidate order and multiplicity without
    requiring the implementation to enumerate skipped rows. -/
structure Plan (rows : List Row) (p : Predicate) where
  candidates : List Row
  mask : Row → Bool
  ordered : candidates = rows.filter mask
  covers : ∀ r ∈ rows, p.eval r = true → mask r = true

variable {rows : List Row} {p : Predicate}

def execute (plan : Plan rows p) := restrict plan.candidates p

theorem correct (plan : Plan rows p) : execute plan = restrict rows p := by
  unfold execute restrict
  rw [plan.ordered]
  exact filter_pushdown rows _ _ plan.covers

theorem interchangeable (a b : Plan rows p) : execute a = execute b :=
  (correct a).trans (correct b).symm

def fullScan (rows : List Row) (p : Predicate) : Plan rows p :=
  ⟨rows, fun _ => true, by simp, by simp⟩

def orderedRange (rows : List Row) (p : Predicate)
    (bounded : ∀ r ∈ rows, r.id ≤ maxId) : Plan rows p :=
  ⟨rangeRows rows p.bounds, fun r => p.bounds.contains r.id, rfl,
    fun r mem hit => bounds_sound p r (bounded r mem) hit⟩

theorem scan_eq_range (bounded : ∀ r ∈ rows, r.id ≤ maxId) :
    execute (fullScan rows p) = execute (orderedRange rows p bounded) :=
  interchangeable _ _

/-- Tie the actual emitted suffix of the extracted visitor to the full scan. -/
theorem scan_eq_visit {S L B R E : Type} {ops : RangeRead S L B R E}
    {log : S → List Row} {root : Option L} {tree : Root} (pred : Predicate)
    (layout : RangeVisit.RootLayout ops log pred.bounds root tree)
    (valid : tree.Exact) (bounded : ∀ r ∈ tree.rows, r.id ≤ maxId) (s : S) :
    ∃ t out, range_visit ops s root (decide (pred.bounds.first ≤ pred.bounds.last)) =
        ok (.Ok (),t) ∧ log t = log s ++ out ∧
        execute (fullScan tree.rows pred) = restrict out pred := by
  obtain ⟨t,run,append⟩ := RangeVisit.visit_correct layout valid s
  exact ⟨t,_,run,append,scan_eq_range bounded⟩

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.SearchStrategy
