import Grouping

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Planner.Folding
open Aeneas Aeneas.Std Result Histogram Grouping

variable {T A F K : Type}

def source : folding.Source (List T) T where
  next_item
    | [] => ok (none,[])
    | x::xs => ok (some x,xs)

def reducer : folding.Step (A → T → A) T A where
  apply f a x := ok (f a x)

/-- A total pure step on a finite iterator. No associativity or
    commutativity is needed for this order-sensitive statement. -/
theorem run (ops : folding.Step F T A) (f : F) (step : A → T → A)
    (law : ∀ a x, ops.apply f a x = ok (step a x)) (xs : List T) (a : A) :
    folding.fold source ops xs a f = ok (xs.foldl step a) := by
  unfold folding.fold
  induction xs generalizing a with
  | nil =>
    unfold folding.fold_loop
    rw [loop]
    simp [folding.fold_loop.body,source]
  | cons x xs ih =>
    unfold folding.fold_loop
    rw [loop]
    have advance : folding.fold_loop.body source ops f (x::xs) a =
        ok (ControlFlow.cont (xs,step a x)) := by
      simp [folding.fold_loop.body,source,law]
    simp only [advance,bind_ok,List.foldl_cons]
    exact ih _

theorem fold (xs : List T) (a : A) (step : A → T → A) :
    folding.fold source reducer xs a step = ok (xs.foldl step a) :=
  run reducer step step (fun _ _ => rfl) xs a

theorem append (xs ys : List T) (a : A) (step : A → T → A) :
    folding.fold source reducer (xs ++ ys) a step =
      (do let prefixResult ← folding.fold source reducer xs a step
          folding.fold source reducer ys prefixResult step) := by
  simp [fold,List.foldl_append]

def checked (n : Nat) : Option Key := if n ≤ limit then some (key n) else none

theorem checked_val (n : Nat) (le : n ≤ limit) : (key n).val = n := by
  simp only [key,UScalar.ofNatCore_val_eq,min_eq_right le]

def plus (a : Option Key) (x : Key) := a.bind fun y => U64.checked_add y x

theorem plus_checked (m : Nat) (x : Key) :
    plus (checked m) x = checked (m+x.val) := by
  by_cases small : m ≤ limit
  · have spec := U64.checked_add_bv_spec (key m) x
    simp only [plus,checked,small,↓reduceIte,Option.bind_some]
    cases eq : U64.checked_add (key m) x with
    | none =>
      rw [eq,checked_val m small,U64.max_eq] at spec
      exact (ite_eq_right (not_le.mpr spec)).symm
    | some y =>
      rw [eq,checked_val m small,U64.max_eq] at spec
      rw [ite_eq_left spec.1]
      exact congrArg some (UScalar.eq_of_val_eq (spec.2.1.trans (checked_val _ spec.1).symm))
  · simp [plus,checked,small,show ¬m+x.val ≤ limit by omega]

theorem aggregate (weight : T → Key) (xs : List T) (m : Nat) :
    xs.foldl (fun a x => plus a (weight x)) (checked m) =
      checked (m + (xs.map fun x => (weight x).val).sum) := by
  induction xs generalizing m with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons,plus_checked,ih,List.map_cons,List.sum_cons,Nat.add_assoc]

theorem sum (xs : List Key) :
    folding.sum source xs = ok (checked (xs.map number).sum) := by
  unfold folding.sum
  rw [run _ _ (fun a x => plus a x) (by intro a x; cases a <;> rfl)]
  have h := aggregate id xs 0
  rw [Nat.zero_add] at h
  exact congrArg ok h

theorem count (xs : List T) :
    folding.count source xs = ok (checked xs.length) := by
  unfold folding.count
  rw [run _ _ (fun a _ => plus a 1#u64) (by intro a x; cases a <;> rfl)]
  have ones : (xs.map fun _ => (1#u64).val).sum = xs.length := by
    induction xs <;> simp_all [Nat.add_comm]
  have h := aggregate (fun _ : T => 1#u64) xs 0
  rw [ones,Nat.zero_add] at h
  exact congrArg ok h

theorem overflow (n : Nat) : checked n = none ↔ limit < n := by
  unfold checked
  split <;> simp_all

def order (lt : T → T → Bool) : folding.Compare Unit T where
  less _ x y := ok (lt x y)

def pick (better : T → T → Bool) : Option T → T → Option T
  | none,x => some x
  | some y,x => if better x y then some x else some y

theorem least (lt : T → T → Bool) (xs : List T) :
    folding.min source (order lt) xs () = ok (xs.foldl (pick lt) none) := by
  unfold folding.min
  apply run
  intro a x
  cases a <;> simp [
    folding.Extreme.Insts.Persist_collections_proof_kernelFoldingStepTOption.apply,order,pick]
  split <;> rfl

theorem greatest (lt : T → T → Bool) (xs : List T) :
    folding.max source (order lt) xs () = ok (xs.foldl (pick (fun x y => lt y x)) none) := by
  unfold folding.max
  apply run
  intro a x
  cases a <;> simp [
    folding.Extreme.Insts.Persist_collections_proof_kernelFoldingStepTOption.apply,order,pick]
  split <;> rfl

theorem min_spec [LinearOrder T] (xs : List T) :
    folding.min source (order (fun x y => decide (x < y))) xs () = ok xs.min? := by
  rw [least]
  cases xs with
  | nil => rfl
  | cons a xs =>
    rw [List.min?_cons',List.foldl_cons]
    change ok (xs.foldl _ (some a)) = _
    induction xs generalizing a with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl_cons,List.foldl_cons,← ih]
      by_cases h : x < a
      · simp [pick,h,min_eq_right h.le]
      · simp [pick,h,min_eq_left (le_of_not_gt h)]

theorem max_spec [LinearOrder T] (xs : List T) :
    folding.max source (order (fun x y => decide (x < y))) xs () = ok xs.max? := by
  rw [greatest]
  cases xs with
  | nil => rfl
  | cons a xs =>
    rw [List.max?_cons',List.foldl_cons]
    change ok (xs.foldl _ (some a)) = _
    induction xs generalizing a with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl_cons,List.foldl_cons,← ih]
      by_cases h : a < x
      · simp [pick,h,max_eq_right h.le]
      · simp [pick,h,max_eq_left (le_of_not_gt h)]

/-- Strict replacement keeps the previous representative on ties. -/
theorem keep_tie (lt : T → T → Bool) (old x : T)
    (a : lt old x = false) (b : lt x old = false) :
    pick lt (some old) x = some old ∧
    pick (fun x y => lt y x) (some old) x = some old := by
  simp [pick,a,b]

/-- Reordering requires commuting updates. -/
theorem perm (step : A → T → A) (init : A)
    (comm : ∀ z x y, step (step z x) y = step (step z y) x)
    {xs ys : List T} (p : xs.Perm ys) :
    folding.fold source reducer xs init step = folding.fold source reducer ys init step := by
  rw [fold,fold,p.foldl_eq' (f := step) (fun _ _ _ _ z => comm z _ _)]

variable [LinearOrder K]

def perClass (initial : K → A) (step : A → T → A) (gs : List (K × List T)) :=
  gs.map (fun g => (g.1,folding.fold source reducer g.2 (initial g.1) step))

theorem grouped (f : T → K) (xs : List T) (n : Std.Usize) (len : n.val = xs.length)
    (initial : K → A) (step : A → T → A) :
    ∃ items vs, ranking.group_by adapter (decorate f xs) n = ok (⟨[],none,items⟩,vs) ∧
      perClass initial step (slices items vs) =
        items.map (fun p => (p.1,ok ((matching f p.1 xs).foldl step (initial p.1)))) ∧
      (∀ p ∈ items, folding.count source (matching f p.1 xs) = ok (some p.2)) ∧
      (∀ z, (∀ a x y, step (step a x) y = step (step a y) x) →
        folding.fold source reducer ((slices items vs).flatMap Prod.snd) z step =
          folding.fold source reducer xs z step) := by
  obtain ⟨items,vs,h,_,flat,view,freq,_⟩ := classes f xs n len
  refine ⟨items,vs,h,?_,?_,fun z comm => perm step z comm flat⟩
  · simp [perClass,view,Function.comp_def,fold]
  · intro p mem
    have size := freq p mem
    rw [List.count_eq_length_filter,List.filter_map,List.length_map] at size
    change (matching f p.1 xs).length = p.2.val at size
    rw [count,size,checked,ite_eq_left (bound p.2),key_id]

theorem grouped_sum (f : Key → K) (xs : List Key) (n : Std.Usize) (len : n.val = xs.length) :
    ∃ items vs, ranking.group_by adapter (decorate f xs) n = ok (⟨[],none,items⟩,vs) ∧
      (∀ g ∈ slices items vs, folding.sum source g.2 =
        ok (checked ((matching f g.1 xs).map number).sum)) ∧
      folding.sum source ((slices items vs).flatMap Prod.snd) = folding.sum source xs := by
  obtain ⟨items,vs,h,_,flat,view,_,_⟩ := classes f xs n len
  refine ⟨items,vs,h,?_,by rw [sum,sum,(flat.map number).sum_eq]⟩
  rw [view]
  intro g mem
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp mem
  exact sum _

theorem grouped_extrema [LinearOrder T] (f : T → K) (xs : List T) (n : Std.Usize)
    (len : n.val = xs.length) :
    ∃ items vs, ranking.group_by adapter (decorate f xs) n = ok (⟨[],none,items⟩,vs) ∧
      ∀ g ∈ slices items vs,
        folding.min source (order (fun x y => decide (x < y))) g.2 () = ok (matching f g.1 xs).min? ∧
        folding.max source (order (fun x y => decide (x < y))) g.2 () = ok (matching f g.1 xs).max? := by
  obtain ⟨items,vs,h,_,_,view,_,_⟩ := classes f xs n len
  refine ⟨items,vs,h,?_⟩
  rw [view]
  intro g mem
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp mem
  exact ⟨min_spec _,max_spec _⟩

open Rank

/-- The checked sum used by Histogram::emit is bounded by the number of
    records in the bucket, even when the complete query spans more rows. -/
theorem retained_sum {d : Nat} {rows : List Entry} {bs : List Bucket}
    (blocks : Blocks d rows bs) (b : Bucket) (mem : b ∈ bs)
    (n k : Std.Usize) (size : n.val = (texts b).length) :
    ∃ items, ∃ ranked : List (Item String), ∃ units retained avg,
      ranking.group_by Grouping.adapter ((texts b).map fun x => (x,())) n =
        ok (⟨[],none,items⟩,units) ∧
      select k items.reverse = ok (ranked.take k.val) ∧
      folding.sum source ((ranked.take k.val).map Prod.snd) = ok (some retained) ∧
      retained.val = weight (ranked.take k.val) ∧ retained.val ≤ b.count.val ∧
      planner.tail_average (key (b.count.val - retained.val))
        (key (items.length - (ranked.take k.val).length)) = ok avg ∧
      avg.val = (if (ranked.drop k.val).length = 0 then 0 else
        weight (ranked.drop k.val) ⌈/⌉ (ranked.drop k.val).length) := by
  obtain ⟨items,ranked,units,avg,h,_,p,_,sel,av,v⟩ := Grouping.histogram blocks b mem n k size
  obtain ⟨cs,run,ex,_,_⟩ := pairs ((texts b).map fun x => (x,())) n (by simp [size])
  rw [h,Result.ok.injEq] at run
  have eq : items = cs := congrArg Runs.output (congrArg Prod.fst run)
  subst cs
  have total : weight ranked = b.count.val := by
    have w : weight ranked = weight items := (p.map (fun (p : Item String) => p.2.val)).sum_eq
    rw [w,mass,ex.recover]
    simp [texts,bucket_size blocks b mem]
  have split : weight (ranked.take k.val) + weight (ranked.drop k.val) = weight ranked := by
    unfold weight
    rw [← List.sum_append,← List.map_append,List.take_append_drop]
  have le : weight (ranked.take k.val) ≤ b.count.val := by omega
  have fit := le.trans (bound b.count)
  refine ⟨items,ranked,units,key (weight (ranked.take k.val)),avg,h,sel,?_,
    checked_val _ fit,by rw [checked_val _ fit]; exact le,by rw [checked_val _ fit]; exact av,v⟩
  rw [sum,List.map_map]
  change ok (checked (weight (ranked.take k.val))) = _
  rw [checked,ite_eq_left fit]

/-- With strict replacement, a tie retains the first representative even
    when distinct records compare equal on a projected field. -/
def First (r : T → T → Prop) (xs : List T) (best : T) : Prop :=
  (∀ x ∈ xs, r best x) ∧ ∃ pre post, xs = pre ++ best::post ∧ ∀ x ∈ pre, ¬ r x best

theorem first_aux (r : T → T → Prop) [DecidableRel r]
    (trans : ∀ a b c, r a b → r b c → r a c) (total : ∀ a b, r a b ∨ r b a)
    (xs seen : List T) (a : T) (good : First r seen a) :
    ∃ best, xs.foldl (pick (fun x y => decide (¬ r y x))) (some a) = some best ∧
      First r (seen ++ xs) best := by
  induction xs generalizing seen a with
  | nil => exact ⟨a,rfl,by simpa using good⟩
  | cons x xs ih =>
    rw [List.foldl_cons,show seen ++ x::xs = (seen ++ [x]) ++ xs by simp]
    obtain ⟨least,pre,post,eq,earlier⟩ := good
    by_cases h : r a x
    · simp only [pick,h,not_true_eq_false,decide_false,Bool.false_eq_true,↓reduceIte]
      apply ih
      refine ⟨?_,pre,post ++ [x],by simp [eq],earlier⟩
      intro y hy
      rcases List.mem_append.mp hy with m|m
      · exact least y m
      · rwa [List.mem_singleton.mp m]
    · simp only [pick,h,not_false_eq_true,decide_true,↓reduceIte]
      apply ih
      have lt := (total a x).resolve_left h
      refine ⟨?_,seen,[],rfl,fun y hy l => h (trans a y x (least y hy) l)⟩
      intro y hy
      rcases List.mem_append.mp hy with m|m
      · exact trans x a y lt (least y m)
      · have e := List.mem_singleton.mp m
        subst y
        exact (total x x).elim id id

theorem first_best (r : T → T → Prop) [DecidableRel r]
    (trans : ∀ a b c, r a b → r b c → r a c) (total : ∀ a b, r a b ∨ r b a)
    (a : T) (xs : List T) :
    ∃ best, folding.min source (order (fun x y => decide (¬ r y x))) (a::xs) () = ok (some best) ∧
      folding.max source (order (fun x y => decide (¬ r x y))) (a::xs) () = ok (some best) ∧
      First r (a::xs) best := by
  have refl := (total a a).elim id id
  obtain ⟨best,h,first⟩ := first_aux r trans total xs [a] a
    ⟨by simp [refl],[],[],rfl,by simp⟩
  rw [least,greatest,List.foldl_cons]
  exact ⟨best,congrArg ok h,congrArg ok h,first⟩

-- Each group counts only valid lanes. No divisibility or fixed width required.
theorem partitionCount (p : T → Bool) (groups : List (List T)) :
    folding.count source (groups.flatten.filter p) =
      ok (checked (groups.map (fun xs => (xs.filter p).length)).sum) := by
  rw [count]
  have same : (groups.flatten.filter p).length =
      (groups.map (fun xs => (xs.filter p).length)).sum := by
    induction groups with
    | nil => rfl
    | cons xs rest ih => simp only [List.flatten_cons, List.filter_append, List.length_append, List.map_cons, List.sum_cons, ih]
  rw [same]

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Planner.Folding
