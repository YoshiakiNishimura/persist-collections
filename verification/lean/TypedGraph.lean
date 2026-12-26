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


/-- Heterogeneous child types are allowed, but both representatives
    of a class have the exact same output type. -/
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

theorem sound {x y : List A} (h : Alternative x y) : x = y := by
  induction h with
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
  | exchange => rw [commute]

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

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.TypedGraph
