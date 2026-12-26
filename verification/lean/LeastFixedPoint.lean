import FixedPoint

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.TypedGraph.Mu
open scoped Classical
open FixedPoint
noncomputable section
variable {A B C D : Type}

def Additive (f : Finset A → Finset B) := ∀ x y, f (x ∪ y) = f x ∪ f y

/-- A row expansion includes filtering (zero or one), map (one), and
    indexed joins against a fixed relation (zero or more). -/
def expand (r : A → Finset B) (x : Finset A) := x.biUnion r

theorem expandAdd (r : A → Finset B) : Additive (expand r) := by
  intro x y
  ext z
  simp [expand]
  grind

theorem addMono {f : Finset A → Finset B} (h : Additive f) : Monotone f := by
  intro x y sub
  have e := h x y
  rw [Finset.union_eq_right.mpr sub] at e
  exact Finset.union_eq_right.mp e.symm

theorem composeAdd {f : Finset A → Finset B} {g : Finset B → Finset C}
    (a : Additive f) (b : Additive g) : Additive (g ∘ f) := by
  intro x y
  simp only [Function.comp_apply,a x y,b (f x) (f y)]

theorem unionAdd {f g : Finset A → Finset B} (a : Additive f) (b : Additive g) :
    Additive (fun s => f s ∪ g s) := by
  intro x y
  dsimp only
  rw [a,b]
  ext; simp; tauto

theorem unionMono {f g : Finset A → Finset B} (a : Monotone f) (b : Monotone g) :
    Monotone (fun s => f s ∪ g s) := by
  intro x y h
  exact Finset.union_subset_union (a h) (b h)

def combine (f : Finset A → Finset B) (g : Finset A → Finset C)
    (k : B → C → Finset D) (s : Finset A) :=
  (f s).biUnion (fun b => (g s).biUnion (k b))

theorem joinMono {f : Finset A → Finset B} {g : Finset A → Finset C}
    (a : Monotone f) (b : Monotone g) (k : B → C → Finset D) :
    Monotone (combine f g k) := by
  intro x y h z hz
  simp only [combine,Finset.mem_biUnion] at *
  obtain ⟨u,hu,v,hv,out⟩ := hz
  exact ⟨u,a h hu,v,b h hv,out⟩

variable (u : Finset A) (f : Finset A → Finset A)
def clip (s : Finset A) := u ∩ f s

theorem clipMono (h : Monotone f) : Monotone (clip u f) :=
  fun _ _ sub => Finset.inter_subset_inter (Finset.Subset.refl _) (h sub)

theorem clipAdd (h : Additive f) : Additive (clip u f) := by
  intro x y
  simp only [clip,h x y]
  ext; simp; tauto

variable (delta : Bool)
def step (seen frontier : Finset A) := clip u f (if delta then frontier else seen)

def loop (seen frontier : Finset A) : Finset A :=
  if _h : step u f delta seen frontier ⊆ seen then seen
  else loop (seen ∪ step u f delta seen frontier) (step u f delta seen frontier \ seen)
termination_by (u \ seen).card
decreasing_by
  apply Finset.card_lt_card
  constructor
  · intro x hx
    simp at *
    grind
  · intro sub
    apply _h
    intro x hx
    by_contra miss
    have hu : x ∈ u := (Finset.mem_inter.mp hx).1
    have := sub (Finset.mem_sdiff.mpr ⟨hu,miss⟩)
    simp [hx] at this

def mu (seed : Finset A) := loop u f delta seed seed

/-- The outstanding frontier accounts for every consequence not already
    emitted. This is the only part that needs additivity. -/
theorem outstanding (add : delta = true → Additive f) (seen new : Finset A)
    (h : clip u f seen ⊆ seen ∪ new) :
    clip u f (seen ∪ new) ⊆ (seen ∪ new) ∪ step u f delta (seen ∪ new) (new \ seen) := by
  cases delta with
  | false => exact Finset.subset_union_right
  | true =>
    have a := clipAdd u f (add rfl) seen (new \ seen)
    rw [Finset.union_sdiff_self_eq_union] at a
    rw [a]
    exact Finset.union_subset_union h (Finset.Subset.refl _)

variable (seed : Finset A)
def body (s : Finset A) := seed ∪ clip u f s

structure Least (out : Finset A) : Prop where
  bounded : out ⊆ u
  fixed : body u f seed out = out
  least : ∀ t, body u f seed t ⊆ t → out ⊆ t

theorem loopCorrect (mono : Monotone f) (add : delta = true → Additive f)
    (seen front : Finset A) (bounded : seen ⊆ u) (part : front ⊆ seen)
    (base : seed ⊆ seen) (witness : seen ⊆ body u f seed seen)
    (small : ∀ t, body u f seed t ⊆ t → seen ⊆ t)
    (todo : clip u f seen ⊆ seen ∪ step u f delta seen front) :
    Least u f seed (loop u f delta seen front) := by
  induction seen, front using loop.induct u f delta with
  | case1 seen front done =>
    rw [loop,dite_eq_left done]
    exact ⟨bounded,Finset.Subset.antisymm
      (Finset.union_subset base (todo.trans (Finset.union_subset (Finset.Subset.refl _) done)))
      witness,small⟩
  | case2 seen front more ih =>
    rw [loop,dite_eq_right more]
    have sub : step u f delta seen front ⊆ clip u f seen := by
      apply clipMono u f mono
      split <;> simp [part]
    have larger := clipMono u f mono (show seen ⊆ seen ∪ step u f delta seen front from
      Finset.subset_union_left)
    apply ih
    · exact Finset.union_subset bounded (sub.trans Finset.inter_subset_left)
    · exact Finset.sdiff_subset.trans Finset.subset_union_right
    · exact base.trans Finset.subset_union_left
    · exact Finset.union_subset
        (witness.trans (Finset.union_subset_union (Finset.Subset.refl _) larger))
        ((sub.trans larger).trans Finset.subset_union_right)
    · intro t ht
      have st := small t ht
      exact Finset.union_subset st ((sub.trans (clipMono u f mono st)).trans
        (Finset.subset_union_right.trans ht))
    · exact outstanding u f delta add _ _ todo

theorem correct (mono : Monotone f) (add : delta = true → Additive f) (inside : seed ⊆ u) :
    Least u f seed (mu u f delta seed) :=
  loopCorrect u f delta seed mono add seed seed inside (Finset.Subset.refl _)
    (Finset.Subset.refl _) Finset.subset_union_left
    (fun _ h => Finset.subset_union_left.trans h)
    (by simp [step])

theorem same (add : Additive f) (inside : seed ⊆ u) :
    mu u f false seed = mu u f true seed := by
  have a := correct u f false seed (addMono add) (fun _ => add) inside
  have b := correct u f true seed (addMono add) (fun _ => add) inside
  exact Finset.Subset.antisymm (a.least _ (by rw [b.fixed])) (b.least _ (by rw [a.fixed]))

/-- Type-indexed semantic counterpart of Rule. An expansion subsumes
    restrict, map, and finite lookup. No flag can be asserted by the caller. -/
structure Rule (A B : Type) where
  run : Finset A → Finset B
  additive : Bool
  mono : Monotone run
  checked : additive = true → Additive run

def input : Rule A A := ⟨id,true,monotone_id,fun _ _ _ => rfl⟩
def row (r : A → Finset B) : Rule A B :=
  ⟨expand r,true,addMono (expandAdd r),fun _ => expandAdd r⟩
def Rule.thenDo (a : Rule A B) (b : Rule B C) : Rule A C :=
  ⟨b.run ∘ a.run,a.additive && b.additive,b.mono.comp a.mono,
    fun h => composeAdd (a.checked (Bool.and_eq_true_iff.mp h).1)
      (b.checked (Bool.and_eq_true_iff.mp h).2)⟩
def Rule.union (a b : Rule A B) : Rule A B :=
  ⟨fun s => a.run s ∪ b.run s,a.additive && b.additive,unionMono a.mono b.mono,
    fun h => unionAdd (a.checked (Bool.and_eq_true_iff.mp h).1)
      (b.checked (Bool.and_eq_true_iff.mp h).2)⟩
def Rule.join (a : Rule A B) (b : Rule A C) (k : B → C → Finset D) : Rule A D :=
  ⟨combine a.run b.run k,false,joinMono a.mono b.mono k,by simp⟩

theorem derived (r : Rule A A) (inside : seed ⊆ u) :
    Least u r.run seed (mu u r.run r.additive seed) :=
  correct u r.run r.additive seed r.mono r.checked inside

variable [LinearOrder A]
def ordered (s : Finset A) := s.toList.mergeSort (fun a b => decide (a ≤ b))

theorem optimized (add : Additive f) (inside : seed ⊆ u) :
    Alternative (ordered (mu u f false seed)) (ordered (mu u f true seed)) := by
  rw [same u f seed add inside]
  exact .written _

omit [LinearOrder A] in
theorem reachableSet (edges : A → Finset A) (root : A)
    (inside : root ∈ u) (targets : ∀ x, edges x ⊆ u) :
    mu u (expand edges) delta {root} =
      saturate (fun x y => y ∈ edges x) u {root} := by
  have spec := correct u (expand edges) delta {root}
    (addMono (expandAdd edges)) (fun _ => expandAdd edges) (by simpa)
  let edge := fun x y => y ∈ edges x
  let old := saturate edge u {root}
  have exactOld : ∀ y, y ∈ old ↔ Reach edge root y :=
    exactSet u {root} (fun x _ h => targets x h) (by simp) (by simp [Reach.root])
  have eq : mu u (expand edges) delta {root} = old := by
    apply Finset.Subset.antisymm
    · apply spec.least
      intro z hz
      apply (exactOld z).mpr
      rcases Finset.mem_union.mp hz with a|b
      · obtain rfl := Finset.mem_singleton.mp a
        exact .root
      obtain ⟨x,hx,hz⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp b).2
      exact .follow ((exactOld x).mp hx) hz
    · intro z hz
      have path := (exactOld z).mp hz
      clear hz
      induction path with
      | root =>
        rw [← spec.fixed]
        exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
      | @follow x y _ hxy ih =>
        rw [← spec.fixed]
        exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨targets x hxy,
          Finset.mem_biUnion.mpr ⟨x,ih,hxy⟩⟩)
  exact eq

/-- Indexed adjacency gives exactly the earlier reachability semantics. -/
theorem reachable (edges : A → Finset A) (root : A)
    (inside : root ∈ u) (targets : ∀ x, edges x ⊆ u) :
    ordered (mu u (expand edges) delta {root}) =
      FixedPoint.output (fun x y => y ∈ edges x) root u := by
  rw [reachableSet u delta edges root inside targets]
  rfl

theorem extractedRule (r : Rule A A) (inside : seed ⊆ u) (parent : List A → List B) :
    parent (ordered (mu u r.run false seed)) =
    parent (ordered (mu u r.run r.additive seed)) := by
  cases h : r.additive with
  | false => rfl
  | true => exact sound (.context parent (optimized u r.run seed (r.checked h) inside))

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.TypedGraph.Mu
