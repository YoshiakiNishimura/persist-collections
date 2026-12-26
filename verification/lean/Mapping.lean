import Folding

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Planner.Mapping
open Aeneas Aeneas.Std Result PersistCollections
open mapping.Mapped.Insts (Persist_collections_proof_kernelFoldingSource)
namespace R
abbrev filter := @mapping.Restricted.Insts.Persist_collections_proof_kernelFoldingSource
end R

variable {S T U V A : Type}

def project : mapping.Project (T → U) T U where
  project f x := ok (f x)

def test : mapping.Test (T → Bool) T where
  accepts p x := ok (p x,p)

def mapped (src : folding.Source S T) : folding.Source (mapping.Mapped S (T → U)) U :=
  Persist_collections_proof_kernelFoldingSource src project

def selected (src : folding.Source S T) : folding.Source (mapping.Restricted S (T → Bool)) T :=
  R.filter src test

/-- A finite trace through the first None. This specifies pull order,
    without requiring a materialized intermediate collection. -/
inductive Yields (src : folding.Source S T) : S → List T → Prop where
  | stop (h : src.next_item s = ok (none,t)) : Yields src s []
  | more (h : src.next_item s = ok (some x,t)) (rest : Yields src t xs) :
      Yields src s (x::xs)

variable {src : folding.Source S T} {s : S} {xs : List T}

theorem source_list (xs : List T) : Yields Folding.source xs xs := by
  induction xs with
  | nil => exact .stop (t := []) rfl
  | cons x xs ih => exact .more rfl ih

theorem Yields.map (stream : Yields src s xs) (f : T → U) :
    Yields (mapped src) ⟨s,f⟩ (xs.map f) := by
  induction stream with
  | @stop s t h =>
    apply Yields.stop (t := ⟨t,f⟩)
    simp [mapped,Persist_collections_proof_kernelFoldingSource.next_item,h]
  | @more s x t xs h rest ih =>
    rw [List.map_cons]
    apply Yields.more _ ih
    simp [mapped,Persist_collections_proof_kernelFoldingSource.next_item,h,project]

theorem Yields.run {F : Type} (stream : Yields src s xs) (ops : folding.Step F T A)
    (f : F) (step : A → T → A) (law : ∀ a x, ops.apply f a x = ok (step a x)) (a : A) :
    folding.fold src ops s a f = ok (xs.foldl step a) := by
  unfold folding.fold
  induction stream generalizing a with
  | stop h =>
    unfold folding.fold_loop
    rw [loop]
    simp [folding.fold_loop.body,h]
  | @more s x t xs h rest ih =>
    unfold folding.fold_loop
    rw [loop]
    have go : folding.fold_loop.body src ops f s a =
        ok (ControlFlow.cont (t,step a x)) := by
      simp [folding.fold_loop.body,h,law]
    simp only [go,bind_ok,List.foldl_cons]
    exact ih _

theorem Yields.fold (stream : Yields src s xs) (a : A) (step : A → T → A) :
    folding.fold src Folding.reducer s a step = ok (xs.foldl step a) :=
  stream.run Folding.reducer step step (fun _ _ => rfl) a

namespace R
open mapping.Restricted.Insts.Persist_collections_proof_kernelFoldingSource

theorem end_of_input {t : S} (p : T → Bool) (h : src.next_item s = ok (none,t)) :
    (selected src).next_item ⟨s,p⟩ = ok (none,⟨t,p⟩) := by
  change next_item src test _ = _
  unfold next_item next_item_loop
  rw [loop]
  simp [next_item_loop.body,h]

theorem accept {t : S} {x : T} (p : T → Bool) (h : src.next_item s = ok (some x,t))
    (keep : p x = true) : (selected src).next_item ⟨s,p⟩ = ok (some x,⟨t,p⟩) := by
  change next_item src test _ = _
  unfold next_item next_item_loop
  rw [loop]
  simp [next_item_loop.body,h,test,keep]

theorem reject {t : S} {x : T} (p : T → Bool) (h : src.next_item s = ok (some x,t))
    (skip : p x = false) :
    (selected src).next_item ⟨s,p⟩ = (selected src).next_item ⟨t,p⟩ := by
  change next_item src test _ = next_item src test _
  have go : next_item_loop.body src test ⟨s,p⟩ =
      ok (ControlFlow.cont ⟨t,p⟩) := by simp [next_item_loop.body,h,test,skip]
  unfold next_item next_item_loop
  rw [loop,go,bind_ok]
end R

theorem same_next {t : S} (eq : src.next_item s = src.next_item t)
    (trace : Yields src t xs) : Yields src s xs := by
  cases trace with
  | stop h => exact .stop (eq.trans h)
  | more h tail => exact .more (eq.trans h) tail

theorem Yields.restrict (stream : Yields src s xs) (p : T → Bool) :
    Yields (selected src) ⟨s,p⟩ (xs.filter p) := by
  induction stream with
  | stop h => exact .stop (R.end_of_input p h)
  | @more s x t xs h rest ih =>
    cases hp : p x with
    | true =>
      rw [List.filter_cons_of_pos hp]
      exact .more (R.accept p h hp) ih
    | false =>
      rw [List.filter_cons_of_neg (by simp [hp])]
      exact same_next (R.reject p h hp) ih

theorem identity (stream : Yields src s xs) :
    Yields (mapped src) ⟨s,id⟩ xs := by simpa using stream.map id

theorem compose (stream : Yields src s xs) (f : T → U) (g : U → V) :
    Yields (mapped (mapped src)) ⟨⟨s,f⟩,g⟩ (xs.map (g ∘ f)) ∧
    Yields (mapped src) ⟨s,g ∘ f⟩ (xs.map (g ∘ f)) :=
  ⟨by simpa using (stream.map f).map g,stream.map _⟩

/-- Restrict after projecting is equivalent to testing the pulled-back
    predicate before projecting. No injectivity is required. -/
theorem pullback (stream : Yields src s xs) (f : T → U) (q : U → Bool) :
    Yields (selected (mapped src)) ⟨⟨s,f⟩,q⟩ ((xs.filter (q ∘ f)).map f) ∧
    Yields (mapped (selected src)) ⟨⟨s,q ∘ f⟩,f⟩ ((xs.filter (q ∘ f)).map f) := by
  refine ⟨?_,(stream.restrict _).map _⟩
  simpa only [List.filter_map] using (stream.map f).restrict q

theorem collisions [BEq U] [LawfulBEq U] (stream : Yields src s xs) (f : T → U) (y : U) :
    ∃ ys, Yields (mapped src) ⟨s,f⟩ ys ∧ ys.length = xs.length ∧
      ys.count y = (xs.filter (fun x => f x == y)).length := by
  refine ⟨_,stream.map f,List.length_map f,?_⟩
  rw [List.count_eq_length_filter,List.filter_map,List.length_map]
  rfl

theorem fusion (stream : Yields src s xs) (f : T → U) (a : A) (step : A → U → A) :
    folding.fold (mapped src) Folding.reducer ⟨s,f⟩ a step =
      folding.fold src Folding.reducer s a (fun z x => step z (f x)) := by
  rw [(stream.map f).fold,stream.fold,List.foldl_map]

def pipeline (src : folding.Source S T) (s : S) (p : T → Bool) (f : T → U)
    (a : A) (step : A → U → A) :=
  folding.fold (mapped (selected src)) Folding.reducer ⟨⟨s,p⟩,f⟩ a step

theorem pipeline_spec (stream : Yields src s xs) (p : T → Bool) (f : T → U)
    (a : A) (step : A → U → A) :
    pipeline src s p f a step = ok (((xs.filter p).map f).foldl step a) :=
  ((stream.restrict p).map f).fold a step

/-- Direct fused loop over the original input. Evaluation order matters:
    the function is applied only when the predicate accepts the input. -/
theorem fused (stream : Yields src s xs) (p : T → Bool) (f : T → U)
    (a : A) (step : A → U → A) :
    pipeline src s p f a step =
      folding.fold src Folding.reducer s a (fun z x => if p x then step z (f x) else z) := by
  rw [pipeline_spec stream,stream.fold]
  clear stream
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h,ih]

/-- Post-processing an optimized query consumes its results exactly once. -/
def aggregateRows (rows : List Row) (f : Row → U) (a : A) (step : A → U → A) :=
  folding.fold (mapped Folding.source) Folding.reducer ⟨rows,f⟩ a step

theorem query {state : State} {c : IndexMaintenance.Cache} (cfg : Composition.Config)
    (cost : Composition.Costs) (p : Predicate) (valid : state.Valid)
    (trace : IndexMaintenance.Reach state.rows c) (f : Row → U) (a : A) (step : A → U → A) :
    aggregateRows (Composition.query cfg cost p state c) f a step =
      ok (((restrict state.rows p).map f).foldl step a) := by
  rw [Composition.query_correct valid (Composition.compatible cfg cost p trace)]
  exact ((source_list _).map f).fold a step

theorem recovered {state : State} {backend : Persistence.Backend} {rows : List Row}
    {p : Predicate} (read : Persistence.Reads p backend state rows)
    (f : Row → U) (a : A) (step : A → U → A) :
    aggregateRows rows f a step = pipeline Folding.source state.rows p.eval f a step := by
  obtain ⟨_,eq⟩ := Persistence.specification read
  rw [pipeline_spec (source_list _),eq]
  exact ((source_list _).map f).fold a step

/-- The actual key-decoration projection used before group_by. -/
theorem decorate (stream : Yields src s xs) (key : T → U) :
    Yields (mapped src) ⟨s,fun x => (key x,x)⟩ (Grouping.decorate key xs) :=
  stream.map _

theorem Yields.sum {src : folding.Source S Std.U64} {xs : List Std.U64}
    (stream : Yields src s xs) :
    folding.sum src s = folding.sum Folding.source xs := by
  unfold folding.sum
  rw [stream.run _ _ (fun a x => Folding.plus a x) (by intro a x; cases a <;> rfl),
    Folding.run _ _ (fun a x => Folding.plus a x) (by intro a x; cases a <;> rfl)]

theorem checked_sum (stream : Yields src s xs) (p : T → Bool) (f : T → Std.U64) :
    folding.sum (mapped (selected src)) ⟨⟨s,p⟩,f⟩ =
      ok (Folding.checked ((xs.filter p).map (number ∘ f)).sum) := by
  rw [((stream.restrict p).map f).sum,Folding.sum,List.map_map]

theorem count (stream : Yields src s xs) (p : T → Bool) (f : T → U) :
    folding.count (mapped (selected src)) ⟨⟨s,p⟩,f⟩ =
      ok (Folding.checked (xs.filter p).length) := by
  have trace := (stream.restrict p).map f
  have eq : folding.count (mapped (selected src)) ⟨⟨s,p⟩,f⟩ =
      folding.count Folding.source ((xs.filter p).map f) := by
    unfold folding.count
    rw [trace.run _ _ (fun a _ => Folding.plus a 1#u64) (by intro a x; cases a <;> rfl),
      Folding.run _ _ (fun a _ => Folding.plus a 1#u64) (by intro a x; cases a <;> rfl)]
  rw [eq,Folding.count,List.length_map]

open Histogram Rank

theorem retained {d : Nat} {rows : List Entry} {bs : List Bucket}
    (blocks : Blocks d rows bs) (b : Bucket) (mem : b ∈ bs)
    (n k : Std.Usize) (size : n.val = (texts b).length) :
    ∃ items, ∃ ranked : List (Item String), ∃ units total,
      ranking.group_by Grouping.adapter ((texts b).map fun x => (x,())) n =
        ok (⟨[],none,items⟩,units) ∧
      select k items.reverse = ok (ranked.take k.val) ∧
      folding.sum (mapped Folding.source) ⟨ranked.take k.val,Prod.snd⟩ = ok (some total) ∧
      total.val = weight (ranked.take k.val) ∧ total.val ≤ b.count.val := by
  obtain ⟨items,ranked,units,total,_,h,sel,sum,v,le,_⟩ :=
    Folding.retained_sum blocks b mem n k size
  exact ⟨items,ranked,units,total,h,sel,((source_list _).map Prod.snd).sum.trans sum,v,le⟩

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Planner.Mapping
