import Mapping

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Planner.Joining
open Aeneas Aeneas.Std Result PersistCollections Mapping
open joining.Product.Insts (Persist_collections_proof_kernelFoldingSourcePair)

variable {S L R U A : Type}

/-- The right buffer is immutable after first demand. Its cursor is modeled
    by the unread suffix. Restart always restores the original sequence. -/
def replay (ys : List R) : joining.Replay (List R) L R where
  restart _ := ok ys
  pull := Folding.source.next_item
  duplicate _ x := ok x

def product (src : folding.Source S L) (ys : List R) :=
  Persist_collections_proof_kernelFoldingSourcePair src (replay ys)

def cross (xs : List L) (ys : List R) := xs.flatMap fun x => ys.map (Prod.mk x)

def pairs (xs : List L) (ys : List R) (rel : L → R → Bool) :=
  (cross xs ys).filter (fun pair => rel pair.1 pair.2)

variable {src : folding.Source S L} {s : S} {xs : List L}

theorem finish_row (ys : List R) (x : L) :
    (product src ys).next_item ⟨s,[],some x⟩ =
      (product src ys).next_item ⟨s,[],none⟩ := by
  simp [product,Persist_collections_proof_kernelFoldingSourcePair.next_item,
    replay,Folding.source,core.option.Option.take]

theorem row (ys rest : List R) (x : L)
    (tail : Yields (product src ys) ⟨s,[],none⟩ (cross xs ys)) :
    Yields (product src ys) ⟨s,rest,some x⟩ (rest.map (Prod.mk x) ++ cross xs ys) := by
  induction rest with
  | nil => exact same_next (finish_row ys x) tail
  | cons y rest ih =>
    rw [List.map_cons,List.cons_append]
    apply Yields.more _ ih
    simp [product,Persist_collections_proof_kernelFoldingSourcePair.next_item,
      replay,Folding.source,core.option.Option.take]

theorem cartesian (left : Yields src s xs) (ys : List R) :
    Yields (product src ys) ⟨s,[],none⟩ (cross xs ys) := by
  induction left with
  | @stop s t h =>
    apply Yields.stop (t := ⟨t,[],none⟩)
    simp [product,Persist_collections_proof_kernelFoldingSourcePair.next_item,
      replay,h,core.option.Option.take]
  | @more s x t xs h tail ih =>
    cases ys with
    | nil =>
      have empty : cross (x::xs) ([] : List R) = [] := by simp [cross]
      rw [empty]
      apply Yields.stop (t := ⟨t,[],none⟩)
      simp [product,Persist_collections_proof_kernelFoldingSourcePair.next_item,
        replay,Folding.source,h,core.option.Option.take]
    | cons y ys =>
      change Yields _ _ ((x,y)::(ys.map (Prod.mk x) ++ cross xs (y::ys)))
      apply Yields.more _ (row (y::ys) ys x ih)
      simp [product,Persist_collections_proof_kernelFoldingSourcePair.next_item,
        replay,Folding.source,h,core.option.Option.take]

theorem join (left : Yields src s xs) (ys : List R) (rel : L → R → Bool) :
    Yields (selected (product src ys)) ⟨⟨s,[],none⟩,fun p => rel p.1 p.2⟩ (pairs xs ys rel) :=
  (cartesian left ys).restrict _

theorem membership (xs : List L) (ys : List R) (rel : L → R → Bool) (x : L) (y : R) :
    (x,y) ∈ pairs xs ys rel ↔ x ∈ xs ∧ y ∈ ys ∧ rel x y = true := by
  simp [pairs,cross,and_assoc]

section Multiplicity
variable [DecidableEq L] [DecidableEq R]

theorem row_count (a x : L) (y : R) (ys : List R) :
    (ys.map (Prod.mk a)).count (x,y) = if a = x then ys.count y else 0 := by
  induction ys with
  | nil => simp
  | cons b ys ih =>
    rw [List.map_cons,List.count_cons,ih,List.count_cons]
    by_cases h : a = x <;> simp [h]

theorem cross_count (xs : List L) (ys : List R) (x : L) (y : R) :
    (cross xs ys).count (x,y) = xs.count x * ys.count y := by
  induction xs with
  | nil => simp [cross]
  | cons a xs ih =>
    change (ys.map (Prod.mk a) ++ cross xs ys).count (x,y) = _
    rw [List.count_append,row_count,ih,List.count_cons,Nat.add_mul]
    by_cases h : a = x <;> simp [h,Nat.add_comm]

/-- A matching value pair occurs once per pair of input positions. -/
theorem multiplicity (xs : List L) (ys : List R) (rel : L → R → Bool) (x : L) (y : R) :
    (pairs xs ys rel).count (x,y) =
      if rel x y then xs.count x * ys.count y else 0 := by
  cases h : rel x y with
  | false => exact List.count_eq_zero_of_not_mem (by simp [membership,h])
  | true =>
    unfold pairs
    rw [List.count_filter (by exact h),cross_count]
    rfl
end Multiplicity

/-- Fully consuming the join through map and fold never requires a product
    buffer. The right-side list models a single materialization. -/
def aggregate (src : folding.Source S L) (s : S) (ys : List R) (rel : L → R → Bool)
    (project : L × R → U) (init : A) (step : A → U → A) :=
  pipeline (product src ys) ⟨s,[],none⟩ (fun p => rel p.1 p.2) project init step

theorem aggregate_spec (left : Yields src s xs) (ys : List R) (rel : L → R → Bool)
    (project : L × R → U) (init : A) (step : A → U → A) :
    aggregate src s ys rel project init step =
      ok (((pairs xs ys rel).map project).foldl step init) :=
  pipeline_spec (cartesian left ys) _ _ _ _

theorem nested_fold (left : Yields src s xs) (ys : List R) (rel : L → R → Bool)
    (project : L × R → U) (init : A) (step : A → U → A) :
    aggregate src s ys rel project init step =
      ok (xs.foldl (fun a x => ys.foldl (fun b y =>
        if rel x y then step b (project (x,y)) else b) a) init) := by
  unfold aggregate
  rw [fused (cartesian left ys),(cartesian left ys).fold]
  simp only [cross,List.foldl_flatMap,List.foldl_map]

theorem restricted (left : Yields src s xs) (ys : List R)
    (p : L → Bool) (q : R → Bool) (rel : L → R → Bool)
    (project : L × R → U) (init : A) (step : A → U → A) :
    aggregate (selected src) ⟨s,p⟩ (ys.filter q) rel project init step =
      ok (((pairs (xs.filter p) (ys.filter q) rel).map project).foldl step init) :=
  aggregate_spec (left.restrict p) _ _ _ _ _

/-- The extracted product followed by the extracted restriction realizes
    exactly the requested multiplicities, including coincident values. -/
theorem exact_join [DecidableEq L] [DecidableEq R] (left : Yields src s xs)
    (ys : List R) (rel : L → R → Bool) :
    ∃ out, Yields (selected (product src ys)) ⟨⟨s,[],none⟩,fun p => rel p.1 p.2⟩ out ∧
      (∀ x y, (x,y) ∈ out ↔ x ∈ xs ∧ y ∈ ys ∧ rel x y = true) ∧
      ∀ x y, out.count (x,y) = if rel x y then xs.count x * ys.count y else 0 :=
  ⟨_,join left ys rel,membership xs ys rel,multiplicity xs ys rel⟩

/-- Both inputs may be restrictions. The right trace is consumed into the
    buffer when the first left element is demanded. -/
theorem both {B : Type} {rightSrc : folding.Source B R} {t : B} {ys : List R}
    (left : Yields src s xs) (right : Yields rightSrc t ys)
    (p : L → Bool) (q : R → Bool) (rel : L → R → Bool) :
    ∃ buffer, Yields (selected rightSrc) ⟨t,q⟩ buffer ∧
      Yields (selected (product (selected src) buffer))
        ⟨⟨⟨s,p⟩,[],none⟩,fun xy => rel xy.1 xy.2⟩ (pairs (xs.filter p) (ys.filter q) rel) :=
  ⟨_,right.restrict q,join (left.restrict p) _ rel⟩

theorem optimized {a b : State} {ca cb : IndexMaintenance.Cache}
    (va : a.Valid) (vb : b.Valid) (ta : IndexMaintenance.Reach a.rows ca)
    (tb : IndexMaintenance.Reach b.rows cb)
    (cfgA cfgB : Composition.Config) (costA costB : Composition.Costs)
    (p q : Predicate) (rel : Row → Row → Bool) (f : Row × Row → U)
    (init : A) (step : A → U → A) :
    aggregate Folding.source (Composition.query cfgA costA p a ca)
      (Composition.query cfgB costB q b cb) rel f init step =
      ok (((pairs (restrict a.rows p) (restrict b.rows q) rel).map f).foldl step init) := by
  rw [Composition.query_correct va (Composition.compatible cfgA costA p ta),
    Composition.query_correct vb (Composition.compatible cfgB costB q tb)]
  exact aggregate_spec (source_list _) _ _ _ _ _

/-- Each recovered version is independent. No cross-store atomic snapshot
    is assumed or established. -/
theorem recovered_inputs {a b : State} {ba bb : Persistence.Backend}
    {p q : Predicate} {left right : List Row}
    (ra : Persistence.Reads p ba a left) (rb : Persistence.Reads q bb b right)
    (rel : Row → Row → Bool) (f : Row × Row → U) (init : A) (step : A → U → A) :
    aggregate Folding.source left right rel f init step =
      ok (((pairs (restrict a.rows p) (restrict b.rows q) rel).map f).foldl step init) := by
  rw [(Persistence.specification ra).2,(Persistence.specification rb).2]
  exact aggregate_spec (source_list _) _ _ _ _ _

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Planner.Joining
