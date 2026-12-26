import TypedGraph

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.TypedGraph.Abstract
open Planner FunctionLaws Propagation
open scoped Classical

variable {A B C D E F K : Type}

/-- Concretization can include schema, provenance and value constraints.
    Precision compares the represented executions, not metadata syntax. -/
abbrev Domain (A D : Type) := D → A → Prop
def Refines (γ : Domain A D) (p q : D) := ∀ x, γ p x → γ q x
theorem trans {γ : Domain A D} {p q r : D} (a : Refines γ p q) (b : Refines γ q r) :
    Refines γ p r := fun x h => b x (a x h)

def both (γ : Domain A D) (δ : Domain B E) : Domain (A × B) (D × E) :=
  fun d x => γ d.1 x.1 ∧ δ d.2 x.2

structure Transfer (γ : Domain A D) (δ : Domain B E) where
  run : A → B
  infer : D → E
  valid : ∀ {d x}, γ d x → δ (infer d) (run x)

variable {γ : Domain A D} {δ : Domain B E} {ε : Domain C F}

def Transfer.thenDo (f : Transfer γ δ) (g : Transfer δ ε) : Transfer γ ε :=
  ⟨g.run ∘ f.run, g.infer ∘ f.infer, fun h => g.valid (f.valid h)⟩

def Transfer.pair {X Y : Type} {η : Domain X Y}
    (f : Transfer γ δ) (g : Transfer ε η) : Transfer (both γ ε) (both δ η) :=
  ⟨fun x => (f.run x.1,g.run x.2),fun d => (f.infer d.1,g.infer d.2),
    fun h => ⟨f.valid h.1,g.valid h.2⟩⟩

/-- Combine two analyses of the same operator by intersection. -/
def reduce (γ : Domain A D) (δ : Domain A E) : Domain A (D × E) :=
  fun d x => γ d.1 x ∧ δ d.2 x

def Transfer.combine {X Y : Type} {μ : Domain A X} {ν : Domain B Y}
    (f : Transfer γ δ) (g : Transfer μ ν) (same : f.run = g.run) :
    Transfer (reduce γ μ) (reduce δ ν) where
  run := f.run
  infer := fun p => (f.infer p.1,g.infer p.2)
  valid := by
    intro p x h
    exact ⟨f.valid h.1,by rw [same]; exact g.valid h.2⟩

inductive Size where | zero | one | many
abbrev Card := Size → Prop
def size : Nat → Size
  | 0 => .zero
  | 1 => .one
  | _ + 2 => .many

def represents : Domain (List A) Card := fun p xs => p (size xs.length)
def le (p q : Card) := ∀ s, p s → q s
def lub (p q : Card) : Card := fun s => p s ∨ q s
def glb (p q : Card) : Card := fun s => p s ∧ q s

theorem lattice (p q r : Card) :
    (le (lub p q) r ↔ le p r ∧ le q r) ∧
    (le r (glb p q) ↔ le r p ∧ le r q) := by
  unfold le lub glb
  grind

def filtered (p : Card) : Card := fun s =>
  ∃ n m, p (size n) ∧ m ≤ n ∧ size m = s
def groupedCard (p : Card) : Card := fun s => p s ∨ (p .many ∧ s = .one)
def paired (p : Card × Card) : Card := fun s =>
  ∃ n m k, p.1 (size n) ∧ p.2 (size m) ∧ k ≤ n*m ∧ size k = s
def foldCard (p : Card) : Card := fun s => (∃ t, p t) ∧ s = .one

theorem monotone {p q : Card} (h : le p q) (r : Card) :
    le (filtered p) (filtered q) ∧ le (groupedCard p) (groupedCard q) ∧
    le (foldCard p) (foldCard q) ∧ le (paired (p,r)) (paired (q,r)) := by
  unfold le filtered groupedCard foldCard paired at *
  grind

def restrict (test : A → Bool) : Transfer (represents (A := A)) (represents (A := A)) where
  run := List.filter test
  infer := filtered
  valid := fun {_p xs} h => ⟨xs.length,_,h,List.length_filter_le test xs,rfl⟩

def project (f : A → B) :
    Transfer (represents (A := A)) (represents (A := B)) where
  run := List.map f
  infer := id
  valid := by intro p xs h; simpa [represents] using h

def join (rel : A → B → Bool) :
    Transfer (both (represents (A := A)) (represents (A := B))) (represents (A := A × B)) where
  run := fun x => Joining.pairs x.1 x.2 rel
  infer := paired
  valid := by
    intro p x h
    refine ⟨x.1.length,x.2.length,_,h.1,h.2,?_,rfl⟩
    unfold Joining.pairs
    apply le_trans (List.length_filter_le _ _)
    exact le_of_eq (List.length_product x.1 x.2)

theorem dedupCard [DecidableEq A] (xs : List A) (p : Card) (h : p (size xs.length)) :
    groupedCard p (size xs.dedup.length) := by
  have sub := (List.dedup_sublist xs).length_le
  have nz := List.dedup_eq_nil xs
  simp only [← List.length_eq_zero_iff] at nz
  unfold groupedCard
  cases a : xs.length with
  | zero => rw [show xs.dedup.length = 0 by omega,← a]; exact Or.inl h
  | succ n =>
    cases n with
    | zero => rw [show xs.dedup.length = xs.length by omega]; exact Or.inl h
    | succ n =>
      rw [a] at h
      cases b : xs.dedup.length with
      | zero => omega
      | succ k => cases k with
        | zero => exact Or.inr ⟨h,rfl⟩
        | succ k => exact Or.inl h

def groups [LinearOrder K] (key : A → K) (init : B) (step : B → A → B) :
    Transfer (represents (A := A)) (represents (A := K × B)) where
  run := fun xs => Propagation.aggregate xs key init step
  infer := groupedCard
  valid := by
    intro p xs h
    simp only [represents,Propagation.aggregate,Typed.groups,List.length_map,List.length_mergeSort]
    exact dedupCard (xs.map key) p (by simpa [represents] using h)

def distinct [LinearOrder A] :
    Transfer (represents (A := A)) (represents (A := A)) where
  run := stableDistinct
  infer := groupedCard
  valid := by
    intro p xs h
    simp only [represents,stableDistinct,List.length_reverse]
    exact dedupCard xs.reverse p (by simpa [represents] using h)

def fold (init : B) (step : B → A → B) :
    Transfer (represents (A := A)) (represents (A := B)) :=
  ⟨fun xs => [xs.foldl step init],foldCard,fun h => ⟨⟨_,h⟩,rfl⟩⟩

/-- Interpreting the cardinality masks used by the implementation. -/
def atMostOne : Card := fun s => s ≠ .many
def onlyEmpty : Card := fun s => s = .zero

theorem uniqueReduction (xs : List A) (k : A → K) (nd : (xs.map k).Nodup)
    (constant : ∀ x ∈ xs, ∀ y ∈ xs, k x = k y) {p : Card} (ok : represents p xs) :
    represents (glb p atMostOne) xs := by
  refine ⟨ok,?_⟩
  match xs with
  | [] => simp [atMostOne,size]
  | [_] => simp [atMostOne,size]
  | a :: b :: rest =>
    have e := constant a (by simp) b (by simp)
    simp [e] at nd

theorem maskKey {xs : List A} {p : Card} (h : represents p xs)
    (guard : le p atMostOne) (k : A → K) : (xs.map k).Nodup := by
  have b := guard _ h
  match xs with
  | [] => simp
  | [_] => simp
  | _ :: _ :: _ => exact False.elim (b rfl)

theorem optimized (t : Transfer γ (represents (A := B))) {d : D} {x : A}
    (h : γ d x) {candidate : List B} (proof : Alternative (t.run x) candidate) :
    candidate = t.run x ∧ represents (t.infer d) candidate := by
  rw [← sound proof]
  exact ⟨rfl,t.valid h⟩

theorem skipDistinct [LinearOrder B] (t : Transfer γ (represents (A := B))) {d : D} {x : A}
    (h : γ d x) (guard : le (t.infer d) atMostOne)
    {candidate : List B} (proof : Alternative (t.run x) candidate) :
    stableDistinct (t.run x) = candidate := by
  have nd := maskKey (t.valid h) guard id
  simp only [List.map_id_fun] at nd
  exact sound (Alternative.trans (Propagation.skipUnique nd) proof)

theorem skipGroups [LinearOrder K] (t : Transfer γ (represents (A := B))) {d : D} {x : A}
    (h : γ d x) (guard : le (t.infer d) atMostOne)
    (k : B → K) (init : C) (step : C → B → C) :
    Propagation.aggregate (t.run x) k init step =
      (Functional.singletonGroups (t.run x) k).map (fun g => (g.1,g.2.foldl step init)) :=
  sound (Propagation.groupRewrite k init step (maskKey (t.valid h) guard k))

theorem skipEmpty (t : Transfer γ (represents (A := B))) {d : D} {x : A}
    (h : γ d x) (guard : le (t.infer d) onlyEmpty) :
    t.run x = [] := by
  have b := guard _ (t.valid h)
  cases e : t.run x with
  | nil => rfl
  | cons y ys =>
    rw [e,List.length_cons] at b
    cases ys <;> simp [onlyEmpty,size] at b

/-- A second domain: the ordered source projection is an occurrence key. -/
def keyed (k : A → K) : Domain (List A) Bool :=
  fun b xs => b = true → (xs.map k).Nodup

def restrictKey (test : A → Bool) (k : A → K) : Transfer (keyed k) (keyed k) :=
  ⟨List.filter test,id,fun h b => (Propagation.restriction test k (h b)).2⟩

def joinKey (rel : A → B → Bool) (l : A → K) (r : B → C) :
    Transfer (both (keyed l) (keyed r)) (keyed (fun z : A × B => (l z.1,r z.2))) where
  run := fun x => Joining.pairs x.1 x.2 rel
  infer := fun b => b.1 && b.2
  valid := by
    intro b x h e
    obtain ⟨a,c⟩ := Bool.and_eq_true_iff.mp e
    exact Propagation.pairKey rel l r (h.1 a) (h.2 c)

def groupKey [LinearOrder K] (key : A → K) (init : B) (step : B → A → B) :
    Transfer (keyed key) (keyed (Prod.fst : K × B → K)) where
  run := fun xs => Propagation.aggregate xs key init step
  infer := fun _ => true
  valid := fun _ _ => (Propagation.grouped key init step).1

/-- Combine occurrence keys with cardinality, compose two operators,
    and discharge the parent rewrite from the output invariant. -/
theorem combinedGroup [LinearOrder K] [LinearOrder (K × B)]
    (test : A → Bool) (key : A → K) (init : B) (step : B → A → B)
    {p : Card × Bool} {xs : List A} (h : reduce represents (keyed key) p xs) :
    let t := ((restrict test).combine (restrictKey test key) rfl).thenDo
      ((groups key init step).combine (groupKey key init step) rfl)
    represents (t.infer p).1 (t.run xs) ∧
    Alternative (stableDistinct (t.run xs)) (t.run xs) := by
  intro t
  have ok := t.valid h
  have nd : ((t.run xs).map Prod.fst).Nodup := ok.2 rfl
  exact ⟨ok.1,Propagation.skipUnique (nd.of_map _)⟩

/-- An executable mask guard may also keep the input cardinality when
    grouping by a key, or when distinct is known to be redundant. -/
theorem exactGroups [LinearOrder K] (k : A → K) (init : B) (step : B → A → B)
    {p : Card} {xs : List A} (ok : represents p xs) (nd : (xs.map k).Nodup) :
    represents p (Propagation.aggregate xs k init step) := by
  simpa [represents,Propagation.aggregate,Typed.groups,nd.dedup] using ok

theorem exactDistinct [LinearOrder A] {p : Card} {xs : List A}
    (h : represents p xs) (nd : xs.Nodup) : represents p (stableDistinct xs) := by
  rw [sound (Propagation.skipUnique nd)]
  exact h

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.TypedGraph.Abstract
