import Relational
import Homomorphism

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.TypedGraph
open Planner FunctionLaws
open scoped Classical

variable {A B K S : Type}

/-- Right-major probing appends to a separate bucket for each left
    occurrence. This models the list at a single fixed left position. -/
def probe (rel : A → B → Bool) (ys : List B) (x : A) :=
  ys.foldl (fun bucket y => if rel x y then bucket ++ [(x,y)] else bucket) []

theorem probe_eq (rel : A → B → Bool) (ys : List B) (x : A) :
    probe rel ys x = (ys.map (Prod.mk x)).filter (fun z => rel z.1 z.2) := by
  induction ys using List.reverseRecOn with
  | nil => rfl
  | append_singleton ys y ih =>
    unfold probe at *
    cases h : rel x y <;> simp [List.foldl_append,h,ih]

theorem commute (xs : List A) (ys : List B) (rel : A → B → Bool) :
    xs.flatMap (probe rel ys) = Joining.pairs xs ys rel := by
  simp only [Joining.pairs,Joining.cross,List.filter_flatMap]
  exact congrArg (fun f => xs.flatMap f) (funext (probe_eq rel ys))

def buckets [LinearOrder K] (k : A → K) (xs : List A) :=
  Relational.stream k [] (fun vs x => vs ++ [x])
    ((xs.map k).dedup.mergeSort (fun a b => decide (a ≤ b))) xs

theorem groups_eq [LinearOrder K] (k : A → K) (xs : List A) :
    buckets k xs = Typed.groups k xs := by
  unfold buckets Typed.groups
  rw [Relational.group_fold]
  unfold Relational.materialize
  have aux (ks : List K) (h : ∀ y ∈ ks, y ∈ xs.map k) :
      ks.filterMap (fun y =>
        let vs := xs.filter (fun x => decide (k x = y))
        if vs.isEmpty then none else some (y, vs.foldl Typed.emit [])) =
      ks.map (fun y => (y, xs.filter (fun x => decide (k x = y)))) := by
    induction ks with
    | nil => rfl
    | cons z ks ih =>
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (h z (by simp))
      have hn : (xs.filter (fun a => decide (k a = k x))).isEmpty = false := by
        simp; exact ⟨x,hx,rfl⟩
      have rest := ih (fun y hy => h y (by simp [hy]))
      simp only [Typed.materialize,List.nil_append] at rest
      simp only [List.filterMap_cons,hn,Bool.false_eq_true,↓reduceIte,Typed.materialize,
        List.nil_append,List.map_cons,rest]
  exact aux _ (by simp)


/-- Dependence is constancy on each fiber of a projection. -/
def Depends {X Y Z : Type} (π : X → Y) (f : X → Z) :=
  ∀ x y, π x = π y → f x = f y

theorem factor {X Y Z : Type} (π : X → Y) (g : Y → Z) :
    Depends π (g ∘ π) := fun _ _ h => congrArg g h

variable {C : Type}

theorem expand (xs : List A) (ys : List B) (r : A → B → Bool) :
    Joining.pairs xs ys r =
      xs.flatMap fun a => ys.flatMap fun b => if r a b then [(a,b)] else [] := by
  simp only [Joining.pairs,Joining.cross,List.filter_flatMap]
  congr 1
  funext a
  induction ys with
  | nil => rfl
  | cons b bs ih => cases h : r a b <;> simp [h,ih]

theorem pushL (xs : List A) (ys : List B) (r : A → B → Bool) (p : A → Bool) :
    (Joining.pairs xs ys r).filter (p ∘ Prod.fst) =
    Joining.pairs (xs.filter p) ys r := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [Joining.pairs,Joining.cross,List.flatMap_cons,List.filter_append] at *
    have aux : ((ys.map (Prod.mk a)).filter (fun z => r z.1 z.2)).filter
        (p ∘ Prod.fst) = if p a then (ys.map (Prod.mk a)).filter (fun z => r z.1 z.2) else [] := by
      clear ih
      induction ys with
      | nil => simp
      | cons b bs h => cases hp : p a <;> cases hr : r a b <;> simp_all
    rw [aux,ih]
    cases h : p a <;> simp [h,List.filter_append]

theorem pushR (xs : List A) (ys : List B) (r : A → B → Bool) (p : B → Bool) :
    (Joining.pairs xs ys r).filter (p ∘ Prod.snd) =
    Joining.pairs xs (ys.filter p) r := by
  simp only [expand,List.filter_flatMap]
  congr 1
  funext a
  induction ys with
  | nil => rfl
  | cons b bs ih =>
    cases h : p b <;> cases g : r a b <;> simp [h,g,ih]

theorem reassoc (xs : List A) (ys : List B) (zs : List C)
    (r : A → B → Bool) (s : B → C → Bool) :
    Joining.pairs (Joining.pairs xs ys r) zs (fun ab c => s ab.2 c) =
    (Joining.pairs xs (Joining.pairs ys zs s) (fun a bc => r a bc.1)).map
      (fun t => ((t.1,t.2.1),t.2.2)) := by
  simp only [expand,List.flatMap_assoc,List.map_flatMap]
  congr 1
  funext a
  congr 1
  funext b
  cases h : r a b <;> simp [h]
  induction zs with
  | nil => rfl
  | cons c cs ih => cases g : s b c <;> simp [h,g,ih]

namespace Attributes

abbrev Row (T : Type) := Nat → T

/-- Rows are extended outside their schema arbitrarily. Finite support
    ensures that no such extension is observed. -/
def Supported (s : Finset Nat) (f : Row A → B) :=
  ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y

theorem column (i : Nat) : Supported {i} (fun x : Row A => x i) :=
  fun _ _ h => h i (by simp)

theorem constant (v : B) : Supported ∅ (fun _ : Row A => v) := fun _ _ _ => rfl

variable {s t : Finset Nat} {f : Row A → B} {g : Row A → C}

theorem map (h : Supported s f) (u : B → K) : Supported s (u ∘ f) :=
  fun x y e => congrArg u (h x y e)

theorem zip (h : Supported s f) (k : Supported t g) :
    Supported (s ∪ t) (fun x => (f x,g x)) := by
  intro x y e
  dsimp only
  rw [h x y (fun i hi => e i (Finset.mem_union_left _ hi)),
      k x y (fun i hi => e i (Finset.mem_union_right _ hi))]

theorem compose (h : Supported s f) (fields : Nat → Row K → A)
    (deps : Nat → Finset Nat) (ok : ∀ i ∈ s, Supported (deps i) (fields i)) :
    Supported (s.biUnion deps) (fun x => f (fun i => fields i x)) := by
  intro x y e
  apply h
  intro i hi
  exact ok i hi x y fun j hj => e j (Finset.mem_biUnion.mpr ⟨i,hi,hj⟩)

def cat (w : Nat) (z : Row A × Row A) : Row A :=
  fun i => if i < w then z.1 i else z.2 (i-w)

def shift (w : Nat) (p : Row A → Bool) (y : Row A) := p (fun i => y (i-w))

variable {p : Row A → Bool}

theorem shifted (w : Nat) (h : Supported s p) :
    Supported (s.image (fun i => i-w)) (shift w p) :=
  fun _ _ e => h _ _ fun i hi => e _ (Finset.mem_image.mpr ⟨i,hi,rfl⟩)

theorem project (xs : List A) (u : A → B) (q : B → Bool) :
    (xs.map u).filter q = (xs.filter (q ∘ u)).map u := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : q (u x) <;> simp [h,ih]

theorem exchange (xs : List A) (q r : A → Bool) :
    (xs.filter q).filter r = (xs.filter r).filter q := by
  simp only [List.filter_filter,Bool.and_comm]

def joined (w : Nat) (xs ys : List (Row A)) (r : Row A → Row A → Bool) :=
  (Joining.pairs xs ys r).map (cat w)

theorem left (w : Nat) (xs ys : List (Row A)) (r : Row A → Row A → Bool)
    (h : Supported s p) (locality : ∀ i ∈ s, i < w) :
    (joined w xs ys r).filter p = joined w (xs.filter p) ys r := by
  have e : p ∘ cat w = p ∘ Prod.fst := by
    funext z
    exact h _ _ fun i hi => by simp [cat,locality i hi]
  unfold joined
  rw [project,e,pushL]

theorem right (w : Nat) (xs ys : List (Row A)) (r : Row A → Row A → Bool)
    (h : Supported s p) (locality : ∀ i ∈ s, w ≤ i) :
    (joined w xs ys r).filter p = joined w xs (ys.filter (shift w p)) r := by
  have e : p ∘ cat w = shift w p ∘ Prod.snd := by
    funext z
    exact h _ _ fun i hi => by simp [cat,Nat.not_lt.mpr (locality i hi)]
  unfold joined
  rw [project,e,pushR]

end Attributes

open Attributes

namespace Functional

def Determines (xs : List (Row A)) (s t : Finset Nat) :=
  ∀ x ∈ xs, ∀ y ∈ xs, (∀ i ∈ s, x i = y i) → ∀ i ∈ t, x i = y i

/-- A finite trace of successful applications in any order. -/
inductive Closure (xs : List (Row A)) (s : Finset Nat) : Finset Nat → Prop
  | start : Closure xs s s
  | step {k u v} : Closure xs s k → u ⊆ k → Determines xs u v → Closure xs s (k ∪ v)

theorem close {xs : List (Row A)} {s t : Finset Nat} (h : Closure xs s t) :
    Determines xs s t := by
  induction h with
  | start => exact fun _ _ _ _ e => e
  | step _ sub fd ih =>
    intro x hx y hy e i hi
    have known := ih x hx y hy e
    rcases Finset.mem_union.mp hi with hk | hv
    · exact known i hk
    · exact fd x hx y hy (fun j hj => known j (sub hj)) i hv

theorem unique {xs : List (Row A)} {s t : Finset Nat} (h : Closure xs s t)
    (key : Row A → K) (q : Row A → B)
    (nd : (xs.map key).Nodup) (reads : Supported t key)
    (reflects : ∀ x y, q x = q y → ∀ i ∈ s, x i = y i) :
    (xs.map q).Nodup := by
  unfold List.Nodup at *
  rw [List.pairwise_map] at *
  exact nd.imp_of_mem fun hx hy ne eq =>
    ne (reads _ _ (close h _ hx _ hy (reflects _ _ eq)))

theorem single [DecidableEq K] (xs : List A) (k : A → K) (x : A)
    (nd : (xs.map k).Nodup) (hx : x ∈ xs) :
    xs.filter (fun y => decide (k y = k x)) = [x] := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    simp only [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp hx with rfl | hm
    · have e : xs.filter (fun y => decide (k y = k x)) = [] := by
        rw [List.filter_eq_nil_iff]
        exact fun y hy he => nd.1 (List.mem_map.mpr ⟨y,hy,of_decide_eq_true he⟩)
      simp [e]
    · have ne : k a ≠ k x := fun e => nd.1 (List.mem_map.mpr ⟨x,hm,e.symm⟩)
      simp [ne,ih nd.2 hm]

def singletonGroups [LinearOrder K] (xs : List A) (k : A → K) :=
  (xs.mergeSort (fun a b => decide (k a ≤ k b))).map fun x => (k x,[x])

theorem groups [LinearOrder K] (xs : List A) (k : A → K) (nd : (xs.map k).Nodup) :
    Typed.groups k xs = singletonGroups xs k := by
  unfold Typed.groups singletonGroups
  rw [nd.dedup, ← List.map_mergeSort (r := fun a b => decide (k a ≤ k b))
    (fun _ _ _ _ => rfl), List.map_map]
  apply List.map_congr_left
  intro x hx
  simp [single xs k x nd (List.mem_mergeSort.mp hx)]

theorem lookup [DecidableEq K] (xs : List A) (ys : List B) (l : A → K) (r : B → K)
    (nd : (ys.map r).Nodup) (covered : ∀ x ∈ xs, l x ∈ ys.map r)
    (f : A × B → C) (g : A → C) (locality : ∀ x y, f (x,y) = g x) :
    (Joining.pairs xs ys (fun a b => decide (l a = r b))).map f = xs.map g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨y,hy,e⟩ := List.mem_map.mp (covered x (by simp))
    have tail := ih fun a ha => covered a (by simp [ha])
    have one : (ys.map (Prod.mk x)).filter (fun z => decide (l z.1 = r z.2)) = [(x,y)] := by
      rw [List.filter_map]
      have eq : (fun z : A × B => decide (l z.1 = r z.2)) ∘ Prod.mk x =
          fun b => decide (r b = r y) := by funext b; simp [e,eq_comm]
      rw [eq,single ys r y nd hy]; rfl
    unfold Joining.pairs Joining.cross at *
    rw [List.flatMap_cons,List.filter_append,one,List.map_append,tail]
    simp [locality]

theorem localProjection (w : Nat) {s : Finset Nat} {f : Row A → B}
    (h : Supported s f) (side : ∀ i ∈ s, i < w) (x y : Row A) :
    f (cat w (x,y)) = f x := h _ _ fun i hi => by simp [cat,side i hi]

end Functional

namespace Constraint
theorem keyDetermines {rows : List (Row A)} {s : Finset Nat}
    {key : Row A → B} (nd : (rows.map key).Nodup) (support : Supported s key)
    (t : Finset Nat) : Functional.Determines rows s t := by
  intro x hx y hy agree i _
  have inj := List.inj_on_of_nodup_map nd
  exact congrArg (fun r : Row A => r i) (inj hx hy (support x y agree))


/-- K may be an ordered tuple. The intermediate projection must agree. -/
def Included (xs : List A) (ys : List B) (f : A → K) (g : B → K) :=
  ∀ x ∈ xs, f x ∈ ys.map g

variable {xs : List A} {ys : List B} {zs : List C}
  {f : A → K} {g : B → K} {h : C → K}

theorem refl : Included xs xs f f :=
  fun x hx => List.mem_map.mpr ⟨x,hx,rfl⟩

theorem trans (a : Included xs ys f g) (b : Included ys zs g h) :
    Included xs zs f h := by
  intro x hx
  obtain ⟨y,hy,e⟩ := List.mem_map.mp (a x hx)
  rw [← e]
  exact b y hy

theorem coordinate (a : Included xs ys f g) (p : K → S) :
    Included xs ys (p ∘ f) (p ∘ g) := by
  intro x hx
  obtain ⟨y,hy,e⟩ := List.mem_map.mp (a x hx)
  exact List.mem_map.mpr ⟨y,hy,congrArg p e⟩

variable [LinearOrder K] {l u i j : K}

def Bounded (rows : List A) (k : A → K) (lo hi : K) :=
  ∀ x ∈ rows, lo ≤ k x ∧ k x ≤ hi

theorem inheritRange (a : Included xs ys f g) (b : Bounded ys g l u) :
    Bounded xs f l u := by
  intro x hx
  obtain ⟨y,hy,e⟩ := List.mem_map.mp (a x hx)
  rw [← e]
  exact b y hy

theorem intersect (a : Bounded xs f l u) (b : Bounded xs f i j) :
    Bounded xs f (max l i) (min u j) := fun x hx =>
  ⟨max_le (a x hx).1 (b x hx).1,le_min (a x hx).2 (b x hx).2⟩

theorem constantFD {rows : List (Row K)} {col : Nat}
    (a : Bounded rows (fun r => r col) l l) :
    Functional.Determines rows ∅ {col} := by
  intro x hx y hy _ m hm
  obtain rfl := Finset.mem_singleton.mp hm
  exact (le_antisymm (a x hx).2 (a x hx).1).trans
    (le_antisymm (a y hy).1 (a y hy).2)

def within (k : A → K) (lo hi : K) (x : A) := decide (lo ≤ k x ∧ k x ≤ hi)

theorem keep (a : Bounded xs f l u) (lo : i ≤ l) (hi : u ≤ j) :
    xs.filter (within f i j) = xs := by
  apply List.filter_eq_self.mpr
  intro x hx
  exact decide_eq_true ⟨lo.trans (a x hx).1,(a x hx).2.trans hi⟩

theorem reject (a : Bounded xs f l u)
    (disjoint : u < l ∨ u < i ∨ j < l) :
    xs.filter (within f i j) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro x hx e
  obtain ⟨p,q⟩ := a x hx
  obtain ⟨r,s⟩ := of_decide_eq_true (p := i ≤ f x ∧ f x ≤ j) e
  rcases disjoint with d | d | d
  · exact (not_lt_of_ge (p.trans q)) d
  · exact (not_lt_of_ge (r.trans q)) d
  · exact (not_lt_of_ge (p.trans s)) d

theorem inverted (xs : List A) (f : A → K) (bad : j < i) :
    xs.filter (within f i j) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro x _ e
  obtain ⟨r,s⟩ := of_decide_eq_true (p := i ≤ f x ∧ f x ≤ j) e
  exact (not_lt_of_ge (r.trans s)) bad

end Constraint

/-- Each class preserves the exact output type, even with heterogeneous children. -/
inductive Alternative : {X : Type} → List X → List X → Prop where
  | written {A : Type} (xs : List A) : Alternative xs xs
  | context {A B : Type} (f : List A → List B) {x y} :
      Alternative x y → Alternative (f x) (f y)
  | trans {A : Type} {x y z : List A} : Alternative x y → Alternative y z → Alternative x z
  | sort {A : Type} [LinearOrder A] {p : Facts} {xs : List A} (s : Sound p xs) (h : p.ascending) :
      Alternative (sorted xs) xs
  | distinct {A : Type} [LinearOrder A] {p : Facts} {xs : List A} (s : Sound p xs) (h : p.unique) :
      Alternative (stableDistinct xs) xs
  | coverage {A : Type} [LinearOrder A] {p : Facts} {xs : List A} (s : Sound p xs) (h : p.complete) :
      Alternative [decide (∀ x, x ∈ xs)] [true]
  | filter {A : Type} (xs : List A) (p q : A → Bool) (swap : Bool) :
      Alternative ((xs.filter p).filter q) (xs.filter (Rewrite.combine swap p q))
  | mapped {A B S : Type} (xs : List A) (f : A → B) (step : S → B → S) (z : S) :
      Alternative [(xs.map f).foldl step z] [xs.foldl (fun a x => step a (f x)) z]
  | reduce {A : Type} (xs : List A) (m : Reduction A) :
      Alternative [xs.foldl m.op m.unit] [optimizedReduce m xs]
  | hom {A B : Type} {m : Reduction A} {n : Reduction B} (h : Hom.Homomorphism m n)
      (xs : List A) (x y : Hom.Order) :
      Alternative [Hom.reference h xs x] [Hom.reference h xs y]
  | group {A K : Type} [LinearOrder K] (k : A → K) (xs : List A) :
      Alternative (Typed.groups k xs) (buckets k xs)
  | join {A B K : Type} (k : Typed.Key K) (l : A → K) (r : B → K) (xs : List A) (ys : List B) :
      Alternative (Typed.reference k l r xs ys) (Typed.physical k l r xs ys)
  | exchange {A B : Type} (rel : A → B → Bool) (xs : List A) (ys : List B) :
      Alternative (Joining.pairs xs ys rel) (xs.flatMap (probe rel ys))

  | localLeft {A B : Type} (xs : List A) (ys : List B) (r : A → B → Bool) (p : A → Bool) :
      Alternative ((Joining.pairs xs ys r).filter (p ∘ Prod.fst)) (Joining.pairs (xs.filter p) ys r)
  | localRight {A B : Type} (xs : List A) (ys : List B) (r : A → B → Bool) (p : B → Bool) :
      Alternative ((Joining.pairs xs ys r).filter (p ∘ Prod.snd)) (Joining.pairs xs (ys.filter p) r)
  | chain {A B C : Type} (xs : List A) (ys : List B) (zs : List C)
      (r : A → B → Bool) (s : B → C → Bool) :
      Alternative (Joining.pairs (Joining.pairs xs ys r) zs (fun ab c => s ab.2 c))
        ((Joining.pairs xs (Joining.pairs ys zs s) (fun a bc => r a bc.1)).map
          (fun t => ((t.1,t.2.1),t.2.2)))

  | throughMap {A B : Type} (xs : List A) (u : A → B) (q : B → Bool) :
      Alternative ((xs.map u).filter q) ((xs.filter (q ∘ u)).map u)
  | throughFilter {A : Type} (xs : List A) (q r : A → Bool) :
      Alternative ((xs.filter q).filter r) ((xs.filter r).filter q)
  | throughLeft {A : Type} (w : Nat) (xs ys : List (Attributes.Row A))
      (r : Attributes.Row A → Attributes.Row A → Bool) {s : Finset Nat}
      {p : Attributes.Row A → Bool} (h : Supported s p) (side : ∀ i ∈ s, i < w) :
      Alternative ((joined w xs ys r).filter p) (joined w (xs.filter p) ys r)
  | throughRight {A : Type} (w : Nat) (xs ys : List (Attributes.Row A))
      (r : Attributes.Row A → Attributes.Row A → Bool) {s : Finset Nat}
      {p : Attributes.Row A → Bool} (h : Supported s p) (side : ∀ i ∈ s, w ≤ i) :
      Alternative ((joined w xs ys r).filter p) (joined w xs (ys.filter (shift w p)) r)

  | singletonKeys {A K : Type} [LinearOrder K] (xs : List A) (k : A → K)
      (nd : (xs.map k).Nodup) :
      Alternative (Typed.groups k xs) (Functional.singletonGroups xs k)
  | skipLookup {A B C K : Type} [DecidableEq K] (xs : List A) (ys : List B)
      (l : A → K) (r : B → K) (nd : (ys.map r).Nodup)
      (covered : ∀ x ∈ xs, l x ∈ ys.map r)
      (f : A × B → C) (g : A → C) (locality : ∀ x y, f (x,y) = g x) :
      Alternative ((Joining.pairs xs ys (fun a b => decide (l a = r b))).map f) (xs.map g)

  | skipRange {A K : Type} [LinearOrder K] {xs : List A} {f : A → K} {l u i j : K}
      (a : Constraint.Bounded xs f l u) (lo : i ≤ l) (hi : u ≤ j) :
      Alternative (xs.filter (Constraint.within f i j)) xs
  | emptyRange {A K : Type} [LinearOrder K] {xs : List A} {f : A → K} {l u i j : K}
      (a : Constraint.Bounded xs f l u) (d : u < l ∨ u < i ∨ j < l) :
      Alternative (xs.filter (Constraint.within f i j)) []
  | invertedRange {A K : Type} [LinearOrder K] (xs : List A) (f : A → K) {i j : K}
      (bad : j < i) : Alternative (xs.filter (Constraint.within f i j)) []

theorem sound {x y : List A} (h : Alternative x y) : x = y := by
  induction h with
  | skipRange a lo hi => exact Constraint.keep a lo hi
  | emptyRange a d => exact Constraint.reject a d
  | invertedRange xs f bad => exact Constraint.inverted xs f bad
  | singletonKeys xs k nd => exact Functional.groups xs k nd
  | skipLookup xs ys l r nd cov f g loc => exact Functional.lookup xs ys l r nd cov f g loc
  | written => rfl
  | context _ _ ih => rw [ih]
  | trans _ _ a b => exact a.trans b
  | sort s h => simpa [h] using (skip_sort s).symm
  | distinct s h => simpa [h] using (skip_distinct s).symm
  | coverage s h => simp [s.complete h]
  | filter => exact Rewrite.restrict_pair _ _ _ _
  | mapped => rw [List.foldl_map]
  | reduce => rw [reduce_correct]
  | hom h xs x y => cases x <;> cases y <;> simp [Hom.reference,Hom.interchange h]
  | group => rw [groups_eq]
  | join => rw [Typed.physical_correct]
  | localLeft => exact pushL _ _ _ _
  | localRight => exact pushR _ _ _ _
  | throughMap => exact Attributes.project _ _ _
  | throughFilter => exact Attributes.exchange _ _ _
  | throughLeft w xs ys r h side => exact Attributes.left w xs ys r h side
  | throughRight w xs ys r h side => exact Attributes.right w xs ys r h side
  | chain => exact reassoc _ _ _ _ _
  | exchange => rw [commute]

/-- Any edge invariant under changes to A factors through B on the
    active domain. An empty first input needs no default A. -/
theorem deriveChain (xs : List A) (ys : List B) (zs : List C)
    (r : A → B → Bool) (edge : A × B → C → Bool)
    (h : Depends Prod.snd edge) :
    ∃ s : B → C → Bool,
      Alternative (Joining.pairs (Joining.pairs xs ys r) zs edge)
        ((Joining.pairs xs (Joining.pairs ys zs s) (fun a bc => r a bc.1)).map
          (fun t => ((t.1,t.2.1),t.2.2))) := by
  cases xs with
  | nil => exact ⟨fun _ _ => false, Alternative.written []⟩
  | cons a as =>
    let s := fun b => edge (a,b)
    have e : edge = fun ab c => s ab.2 c := funext fun ab => h ab (a,ab.2) rfl
    exact ⟨s, by rw [e]; exact Alternative.chain _ _ _ _ _⟩

/-- One closure certificate enables both unary eliminations. -/
theorem deriveKeys [LinearOrder B] {xs : List (Row A)} {s t : Finset Nat}
    (h : Functional.Closure xs s t) (key : Row A → K) (q : Row A → B)
    (nd : (xs.map key).Nodup) (reads : Supported t key)
    (reflects : ∀ x y, q x = q y → ∀ i ∈ s, x i = y i) :
    Alternative (stableDistinct (xs.map q)) (xs.map q) ∧
    Alternative (Typed.groups q xs) (Functional.singletonGroups xs q) := by
  have u := Functional.unique h key q nd reads reflects
  have fact : Sound ⟨true,false,false⟩ (xs.map q) := by
    constructor <;> simp [u]
  exact ⟨Alternative.distinct fact rfl,Alternative.singletonKeys xs q u⟩

theorem deriveLookup [DecidableEq B] {xs ys : List (Row A)} {s t d : Finset Nat}
    (h : Functional.Closure ys s t) (key : Row A → K) (l r : Row A → B)
    (nd : (ys.map key).Nodup) (reads : Supported t key)
    (reflects : ∀ x y, r x = r y → ∀ i ∈ s, x i = y i)
    (covered : ∀ x ∈ xs, l x ∈ ys.map r) (w : Nat) (f : Row A → C)
    (support : Supported d f) (side : ∀ i ∈ d, i < w) :
    Alternative ((joined w xs ys (fun a b => decide (l a = r b))).map f) (xs.map f) := by
  unfold joined
  rw [List.map_map]
  exact Alternative.skipLookup xs ys l r (Functional.unique h key r nd reads reflects)
    covered _ f (Functional.localProjection w support side)

/-- An inherited singleton supplies the missing component of a composite
    determinant. The FD then reaches an occurrence key. -/
theorem deriveConstantKey [LinearOrder A] [LinearOrder B]
    {xs ys : List (Row A)} {s t : Finset Nat} {i j : Nat} {v : A}
    (inc : Constraint.Included xs ys (fun x => x i) (fun y => y j))
    (bound : Constraint.Bounded ys (fun y => y j) v v)
    (fd : Functional.Determines xs (s ∪ {i}) t)
    (key : Row A → K) (q : Row A → B) (nd : (xs.map key).Nodup)
    (reads : Supported t key)
    (reflects : ∀ x y, q x = q y → ∀ k ∈ s, x k = y k) :
    Alternative (stableDistinct (xs.map q)) (xs.map q) ∧
    Alternative (Typed.groups q xs) (Functional.singletonGroups xs q) := by
  have const := Constraint.constantFD (Constraint.inheritRange inc bound)
  have first : Functional.Closure xs s (s ∪ {i}) :=
    .step .start (Finset.empty_subset _) const
  have second : Functional.Closure xs s ((s ∪ {i}) ∪ t) :=
    .step first (Finset.Subset.refl _) fd
  exact deriveKeys second key q nd
    (fun x y e => reads x y (fun k hk => e k (Finset.mem_union_right _ hk))) reflects

theorem interchangeable {root x y : List A} (a : Alternative root x)
    (b : Alternative root y) : x = y := (sound a).symm.trans (sound b)

theorem extracted {E : Type} (run : E → List A) (root : List A)
    (expressions : List E) (legal : ∀ e ∈ expressions, Alternative root (run e))
    (score : E → Nat) (accept : E → Bool) (winner : E)
    (chosen : EGraph.extract score accept expressions = some winner) :
    run winner = root ∧ accept winner = true ∧
    ∀ q ∈ expressions, accept q = true → score winner ≤ score q := by
  obtain ⟨mem,ok,best⟩ := EGraph.optimal score accept expressions winner chosen
  exact ⟨(sound (legal winner mem)).symm,ok,best⟩


/-- The three runtime guards are derived by intersecting input facts with
    function laws. Each enabled edge has a derivation at its output type. -/
theorem derive [LinearOrder A] [LinearOrder B] {xs : List A} {p : Facts}
    {f : A → B} (s : Sound p xs) (u : Laws f) :
    let ys := xs.map f
    ((p.ascending && u.monotone) = true → Alternative (sorted ys) ys) ∧
    ((p.unique && u.injective) = true → Alternative (stableDistinct ys) ys) ∧
    ((p.complete && u.surjective) = true → Alternative [decide (∀ y, y ∈ ys)] [true]) := by
  have facts := map_sound s u
  exact ⟨Alternative.sort facts,Alternative.distinct facts,Alternative.coverage facts⟩

theorem singleton [LinearOrder A] (x : A) : Sound ⟨true,true,false⟩ [x] := by
  constructor <;> simp

/-- Rust tuples use lexicographic ordering, so distinct ordered first
    components determine ordering without inspecting the payload. -/
theorem group_facts [LinearOrder K] [LinearOrder (K × List A)]
    (lex : ∀ a b : K × List A, a.1 < b.1 → a ≤ b)
    (k : A → K) (xs : List A) :
    Sound ⟨true,true,false⟩ (Typed.groups k xs) := by
  let keys := (xs.map k).dedup
  have facts : Sound ⟨true,false,false⟩ keys := by
    constructor <;> simp [keys,List.nodup_dedup]
  have s := sort_sound facts
  let decorate := fun y => (y, xs.filter (fun x => decide (k x = y)))
  have nd : (sorted keys).Nodup := s.unique rfl
  change Sound _ ((sorted keys).map decorate)
  constructor
  · intro _
    exact nd.map (fun _ _ h => congrArg Prod.fst h)
  · intro _
    have ordered := s.ascending rfl
    have strict := ordered.and nd
    exact strict.map decorate (fun a b h => lex _ _ (lt_of_le_of_ne h.1 h.2))
  · simp

namespace Propagation
open Constraint

/-- A provenance witness transports any pointwise or pairwise law. It
    deliberately does not transport occurrence uniqueness. -/
def Origin (out : List B) (xs : List A) (back : B → A) :=
  ∀ y ∈ out, back y ∈ xs

variable {xs : List A} {ys : List B} {back : B → A}

theorem inherited (o : Origin ys xs back) (p : A → A → Prop)
    (ok : ∀ x ∈ xs, ∀ y ∈ xs, p x y) :
    ∀ x ∈ ys, ∀ y ∈ ys, p (back x) (back y) :=
  fun x hx y hy => ok _ (o x hx) _ (o y hy)

theorem inclusion (o : Origin ys xs back) (k : A → K) :
    Included ys xs (k ∘ back) k :=
  fun y hy => List.mem_map.mpr ⟨_,o y hy,rfl⟩

theorem restriction (p : A → Bool) (k : A → K) (nd : (xs.map k).Nodup) :
    Origin (xs.filter p) xs id ∧ ((xs.filter p).map k).Nodup :=
  ⟨fun _ h => (List.mem_filter.mp h).1,nd.sublist (List.filter_sublist.map k)⟩

theorem narrowed [LinearOrder K] (k : A → K) (l h : K) :
    Bounded (xs.filter (within k l h)) k l h :=
  fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2

/-- Projection keeps a logical witness even when a column is hidden. -/
theorem computed (f : A → B) (k : A → K) (nd : (xs.map k).Nodup) :
    let rows := xs.map (fun x => (x,f x))
    Origin rows xs Prod.fst ∧ (rows.map (k ∘ Prod.fst)).Nodup ∧
    rows.map Prod.snd = xs.map f := by
  refine ⟨?_,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact hx
  · simpa [List.map_map,Function.comp_def] using nd
  · simp [List.map_map,Function.comp_def]

theorem computedFD {s : Finset Nat} {f : Row A → B} (h : Supported s f)
    (rows : List (Row A)) :
    ∀ a ∈ rows.map (fun x => (x,f x)), ∀ b ∈ rows.map (fun x => (x,f x)),
    (∀ i ∈ s, a.1 i = b.1 i) → a.2 = b.2 := by
  intro a ha b hb
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
  exact h x y

theorem pairOrigins (r : A → B → Bool) :
    Origin (Joining.pairs xs ys r) xs Prod.fst ∧
    Origin (Joining.pairs xs ys r) ys Prod.snd ∧
    ∀ z ∈ Joining.pairs xs ys r, r z.1 z.2 = true := by
  simp [Origin,Joining.pairs,Joining.cross]
  grind

theorem pairKey (r : A → B → Bool) (k : A → K) (m : B → S)
    (l : (xs.map k).Nodup) (h : (ys.map m).Nodup) :
    ((Joining.pairs xs ys r).map (fun z => (k z.1,m z.2))).Nodup := by
  have e : (Joining.cross xs ys).map (fun z => (k z.1,m z.2)) =
      List.product (xs.map k) (ys.map m) := by
    simp [Joining.cross,List.product,List.map_flatMap,List.map_map,Function.comp_def]
    clear l
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]
  have nd : ((Joining.cross xs ys).map (fun z => (k z.1,m z.2))).Nodup :=
    e.symm ▸ l.product h
  exact nd.sublist (List.filter_sublist.map _)

theorem joinBound [LinearOrder K] (l : A → K) (r : B → K) {lo hi : K}
    (ok : Bounded xs l lo hi) :
    Bounded (Joining.pairs xs ys (fun x y => decide (l x = r y)))
      (r ∘ Prod.snd) lo hi := by
  intro z hz
  have o := pairOrigins (xs := xs) (ys := ys) (fun x y => decide (l x = r y))
  have e : l z.1 = r z.2 := of_decide_eq_true (o.2.2 z hz)
  simpa [e] using ok _ (o.1 z hz)

def aggregate [LinearOrder K] (xs : List A) (k : A → K) (init : B) (step : B → A → B) :=
  (Typed.groups k xs).map (fun g => (g.1,g.2.foldl step init))

theorem grouped [LinearOrder K] (k : A → K) (init : B) (step : B → A → B) :
    ((aggregate xs k init step).map Prod.fst).Nodup ∧
    Included (aggregate xs k init step) xs Prod.fst k := by
  constructor
  · simpa [aggregate,Typed.groups,List.map_map,Function.comp_def] using
      (List.mergeSort_perm (xs.map k).dedup (fun a b => decide (a ≤ b))).nodup_iff.mpr
        (List.nodup_dedup _)
  · intro y hy
    simp [aggregate,Typed.groups] at hy
    grind

theorem folded (init : B) (step : B → A → B) (k : B → K) :
    ([xs.foldl step init].map k).Nodup := by simp

theorem groupRewrite [LinearOrder K] (k : A → K) (init : B) (step : B → A → B)
    (nd : (xs.map k).Nodup) :
    Alternative (aggregate xs k init step)
      ((Functional.singletonGroups xs k).map (fun g => (g.1,g.2.foldl step init))) :=
  Alternative.context (fun gs : List (K × List A) =>
    gs.map (fun g : K × List A => (g.1,g.2.foldl step init))) (Alternative.singletonKeys xs k nd)

theorem originsCompose {zs : List C} {prev : C → B}
    (outer : Origin zs ys prev) (inner : Origin ys xs back) :
    Origin zs xs (back ∘ prev) :=
  fun z hz => inner _ (outer z hz)

/-- Coverage can pass through arbitrarily many left-side witnesses;
    the target projection is still the original covered relation. -/
theorem prune [DecidableEq K] {zs : List C} (o : Origin ys xs back)
    (l : A → K) (r : C → K) (nd : (zs.map r).Nodup)
    (inc : Included xs zs l r) (f : B × C → S) (g : B → S)
    (locality : ∀ x y, f (x,y) = g x) :
    Alternative ((Joining.pairs ys zs (fun a b => decide (l (back a) = r b))).map f)
      (ys.map g) :=
  Alternative.skipLookup ys zs (l ∘ back) r nd
    (Constraint.trans (inclusion o l) inc) f g locality

theorem skipUnique [LinearOrder A] (nd : xs.Nodup) :
    Alternative (stableDistinct xs) xs := by
  have fact : Sound ⟨true,false,false⟩ xs := by constructor <;> simp [nd]
  exact Alternative.distinct fact rfl

/-- Rewrite a child, remove grouping buckets on unique keys, fold each
    singleton, then drop the parent's redundant distinct. -/
theorem recursiveGroup [LinearOrder K] [LinearOrder (K × B)]
    {input : List A} (child : Alternative input xs)
    (k : A → K) (init : B) (step : B → A → B) (nd : (xs.map k).Nodup) :
    Alternative (stableDistinct (aggregate input k init step))
      ((Functional.singletonGroups xs k).map (fun g => (g.1,g.2.foldl step init))) := by
  have keys := (grouped (xs := xs) k init step).1
  have uniq : (aggregate xs k init step).Nodup := keys.of_map _
  exact Alternative.trans
    (Alternative.context (fun rows => stableDistinct (aggregate rows k init step)) child)
    (Alternative.trans (skipUnique uniq) (groupRewrite k init step nd))

theorem recursiveFold [LinearOrder B] {input : List A}
    (child : Alternative input xs) (init : B) (step : B → A → B) :
    Alternative (stableDistinct [input.foldl step init]) [xs.foldl step init] :=
  Alternative.trans
    (Alternative.context (fun rows : List A => stableDistinct [rows.foldl step init]) child)
    (skipUnique (by simp))

end Propagation

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.TypedGraph
