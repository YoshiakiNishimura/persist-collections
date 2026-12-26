import Sorting

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Planner.Grouping
open Aeneas Aeneas.Std Result Rank Sorting

variable {K V : Type} [LinearOrder K]

/-- The borrowed class iterator splits the flat payload at successive counts. -/
def slices : List (Item K) → List V → List (K × List V)
  | [], _ => []
  | (a,n)::tail, vs => (a,vs.take n.val)::slices tail (vs.drop n.val)

def matching (f : V → K) (a : K) (vs : List V) := vs.filter (fun v => f v == a)

theorem slice_spec (f : V → K) (vs : List V) (items : List (Item K))
    (ex : Exact (vs.map f) items) :
    (slices items vs).flatMap Prod.snd = vs ∧
    slices items vs = items.map (fun p => (p.1,matching f p.1 vs)) := by
  induction items generalizing vs with
  | nil =>
    have h := congrArg List.length ex.recover
    simp [expand] at h
    simp [h,slices]
  | cons p tail ih =>
    obtain ⟨a,n⟩ := p
    obtain ⟨lt,ord⟩ := List.pairwise_cons.mp ex.ordered
    have rep : vs.map f = List.replicate n.val a ++ expand tail := ex.recover.symm
    have front : (vs.take n.val).map f = List.replicate n.val a := by
      rw [List.map_take,rep]
      simp
    have back : Exact ((vs.drop n.val).map f) tail := by
      refine ⟨ord,fun q mem => ex.positive q (by simp [mem]),?_⟩
      rw [List.map_drop,rep]
      simp
    have left : ∀ v ∈ vs.take n.val, f v = a := by
      intro v mem
      have h := List.mem_map_of_mem (f := f) mem
      rw [front] at h
      exact (List.mem_replicate.mp h).2
    have right : ∀ v ∈ vs.drop n.val, a < f v := by
      intro v mem
      have h := List.mem_map_of_mem (f := f) mem
      rw [← back.recover] at h
      obtain ⟨p,m,r⟩ := List.mem_flatMap.mp h
      rw [(List.mem_replicate.mp r).2]
      exact lt p m
    have split (k : K) : matching f k vs =
        matching f k (vs.take n.val) ++ matching f k (vs.drop n.val) := by
      unfold matching
      rw [← List.filter_append,List.take_append_drop]
    obtain ⟨flat,groups⟩ := ih _ back
    constructor
    · simp [slices,flat]
    · rw [slices,groups,List.map_cons]
      congr 1
      · simp only [Prod.mk.injEq,true_and]
        rw [split]
        unfold matching
        rw [List.filter_eq_self.mpr (by simpa using left),
          List.filter_eq_nil_iff.mpr (by intro v hv; simp [ne_of_gt (right v hv)]),List.append_nil]
      · apply List.map_congr_left
        intro p mem
        rw [split p.1]
        have h : matching f p.1 (vs.take n.val) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro v hv
          simp [left v hv,ne_of_lt (lt p mem)]
        rw [h,List.nil_append]

def cmp (f : V → K) (x y : V) := asc (f x) (f y)

def adapter : ranking.Keyed (List (K × V)) (Runs K) (List V) (Sorting.Cursor (K × V)) where
  sortingSequenceInst := seq (cmp Prod.fst)
  RunsInst := groups
  separate ps := ok (⟨ps.map Prod.fst,none,[]⟩,ps.map Prod.snd)

/-- Both Rust entry points use this same extracted operation. -/
theorem pairs (ps : List (K × V)) (n : Std.Usize) (len : n.val = ps.length) :
    ∃ items, ranking.group_by adapter ps n =
      ok (⟨[],none,items⟩,(ps.mergeSort (cmp Prod.fst)).map Prod.snd) ∧
      Exact ((ps.map Prod.fst).mergeSort asc) items ∧
      (∀ p ∈ items, (ps.map Prod.fst).count p.1 = p.2.val) ∧
      ranking.count_runs groups ⟨(ps.map Prod.fst).mergeSort asc,none,[]⟩ = ok ⟨[],none,items⟩ := by
  have size : n.val = (ps.map Prod.fst).length := by simpa using len
  obtain ⟨ys,items,h,run,e,freq⟩ := sort_counts (ps.map Prod.fst) n size
  rw [extracted _ _ _ size] at h
  rw [Result.ok.injEq] at h
  subst ys
  refine ⟨items,?_,e,freq,run⟩
  have proj : (ps.mergeSort (cmp Prod.fst)).map Prod.fst = (ps.map Prod.fst).mergeSort asc :=
    List.map_mergeSort (by intros; rfl)
  unfold ranking.group_by
  simp only [adapter,extracted _ ps n len,bind_ok,uncurry,proj,run]

def decorate (f : V → K) (xs : List V) := xs.map fun x => (f x,x)

/-- Equivalent elements have equal projected keys. Classes are nonempty
    and strictly key-ordered. Each slice is the original input filtered by
    that key, with the same order and multiplicity. -/
theorem classes (f : V → K) (xs : List V) (n : Std.Usize) (len : n.val = xs.length) :
    ∃ items vs, ranking.group_by adapter (decorate f xs) n = ok (⟨[],none,items⟩,vs) ∧
      Exact (vs.map f) items ∧
      ((slices items vs).flatMap Prod.snd).Perm xs ∧
      slices items vs = items.map (fun p => (p.1,matching f p.1 xs)) ∧
      (∀ p ∈ items, (xs.map f).count p.1 = p.2.val) ∧
      ranking.count_runs groups ⟨(xs.map f).mergeSort asc,none,[]⟩ = ok ⟨[],none,items⟩ := by
  obtain ⟨items,h,e,freq,run⟩ := pairs (decorate f xs) n (by simp [decorate,len])
  have keys : (decorate f xs).map Prod.fst = xs.map f := by simp [decorate,Function.comp_def]
  have vals : ((decorate f xs).mergeSort (cmp Prod.fst)).map Prod.snd =
      xs.mergeSort (cmp f) := by
    have t : ((decorate f xs).mergeSort (cmp Prod.fst)).map Prod.snd =
        ((decorate f xs).map Prod.snd).mergeSort (cmp f) := by
      apply List.map_mergeSort
      simp [decorate,cmp]
    simpa [decorate,Function.comp_def] using t
  have proj : (xs.mergeSort (cmp f)).map f = (xs.map f).mergeSort asc :=
    List.map_mergeSort (by intros; rfl)
  rw [keys,← proj] at e
  rw [vals] at h
  obtain ⟨flat,view⟩ := slice_spec _ _ _ e
  rw [keys] at freq run
  refine ⟨items,_,h,e,by rw [flat]; exact List.mergeSort_perm _ _,?_,freq,run⟩
  rw [view]
  apply List.map_congr_left
  intro p _
  have trans : ∀ a b c, cmp f a b → cmp f b c → cmp f a c := by
    simp only [cmp,asc,byRel,decide_eq_true_eq]
    exact fun _ _ _ => le_trans
  have total : ∀ a b, cmp f a b || cmp f b a := by
    simp only [cmp,asc,byRel,Bool.or_eq_true,decide_eq_true_eq]
    exact fun a b => le_total _ _
  obtain ⟨ys,sort,_,_,stable⟩ := Sorting.stable (cmp f) trans total xs n len
  rw [extracted _ _ _ len,Result.ok.injEq] at sort
  subst ys
  have eq := stable (fun v => f v == p.1) (by
    intro a b ha hb
    simp only [beq_iff_eq] at ha hb
    simp [cmp,asc,byRel,ha,hb])
  exact congrArg (Prod.mk p.1) eq

/-- The unit payload specialization is exactly the multiplicity projection
    of the full partition, including the order of its keys. -/
theorem frequencies (f : V → K) (xs : List V) (n : Std.Usize) (len : n.val = xs.length) :
    ∃ items vs units, ranking.group_by adapter (decorate f xs) n = ok (⟨[],none,items⟩,vs) ∧
      ranking.group_by adapter ((xs.map f).map fun x => (x,())) n =
        ok (⟨[],none,items⟩,units) ∧
      (∀ p ∈ items, (xs.map f).count p.1 = p.2.val) := by
  obtain ⟨items,vs,h,_,_,_,freq,run⟩ := classes f xs n len
  obtain ⟨counts,g,_,_,run'⟩ := pairs ((xs.map f).map fun x => (x,())) n (by simp [len])
  have keys : (((xs.map f).map fun x => (x,())).map Prod.fst) = xs.map f := by simp [Function.comp_def]
  rw [keys,run,Result.ok.injEq] at run'
  have eq := congrArg Runs.output run'
  change items = counts at eq
  subst counts
  exact ⟨items,vs,_,h,g,freq⟩

/-- A classifier represents a relation when equal keys are equivalent
    exactly for related inputs. No order or equality is required on V. -/
theorem equivalence_classes (rel : V → V → Prop) (f : V → K)
    (classifies : ∀ x y, rel x y ↔ f x = f y)
    (xs : List V) (n : Std.Usize) (len : n.val = xs.length) :
    ∃ items vs, ranking.group_by adapter (decorate f xs) n = ok (⟨[],none,items⟩,vs) ∧
      ((slices items vs).flatMap Prod.snd).Perm xs ∧
      (slices items vs).Pairwise (fun a b => a.1 < b.1) ∧
      ∀ g ∈ slices items vs, g.2 ≠ [] ∧
        ∀ x ∈ g.2, ∀ y, y ∈ g.2 ↔ y ∈ xs ∧ rel y x := by
  obtain ⟨items,vs,h,e,flat,view,counts,_⟩ := classes f xs n len
  refine ⟨items,vs,h,flat,?_,?_⟩
  · rw [view,List.pairwise_map]
    exact e.ordered
  · rw [view]
    intro g mem
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
    have pos : 0 < (xs.map f).count p.1 := by rw [counts p hp]; exact e.positive p hp
    obtain ⟨v,hv,eq⟩ := List.mem_map.mp (List.count_pos_iff.mp pos)
    constructor
    · exact List.ne_nil_of_mem (a := v) (List.mem_filter.mpr ⟨hv,beq_iff_eq.mpr eq⟩)
    · intro x hx y
      have key := beq_iff_eq.mp (List.mem_filter.mp hx).2
      simp [matching,classifies,key]

open Histogram

/-- The actual count-only specialization feeds the same Top-K and tail
    average as the previous sorted-run proof on every emitted bucket. -/
theorem histogram {d : Nat} {rows : List Entry} {bs : List Bucket}
    (blocks : Blocks d rows bs) (b : Bucket) (mem : b ∈ bs)
    (n k : Std.Usize) (size : n.val = (texts b).length) :
    ∃ items ranked units avg,
      ranking.group_by adapter ((texts b).map fun x => (x,())) n = ok (⟨[],none,items⟩,units) ∧
      (∀ p ∈ items, (texts b).count p.1 = p.2.val) ∧
      List.Perm ranked items ∧ List.Pairwise ahead ranked ∧
      select k items.reverse = ok (ranked.take k.val) ∧
      planner.tail_average (key (b.count.val - weight (ranked.take k.val)))
        (key (items.length - (ranked.take k.val).length)) = ok avg ∧
      avg.val = (if (ranked.drop k.val).length = 0 then 0 else
        weight (ranked.drop k.val) ⌈/⌉ (ranked.drop k.val).length) := by
  obtain ⟨ys,items,ranked,avg,m,h,run,_,freq,_,_,perm,ord,sel,av,v⟩ :=
    sort_bucket blocks b mem n k size
  rw [extracted _ _ _ size,Result.ok.injEq] at h
  subst ys
  obtain ⟨cs,g,_,_,run'⟩ := pairs ((texts b).map fun x => (x,())) n (by simp [size])
  have keys : (((texts b).map fun x => (x,())).map Prod.fst) = texts b := by simp [Function.comp_def]
  rw [keys,run,Result.ok.injEq] at run'
  have eq := congrArg Runs.output run'
  change items = cs at eq
  subst cs
  exact ⟨items,ranked,_,avg,g,freq,perm,ord,sel,av,v⟩

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Planner.Grouping
