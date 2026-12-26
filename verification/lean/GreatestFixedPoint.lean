import LeastFixedPoint

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.TypedGraph.Nu
open scoped Classical
noncomputable section

variable {A B : Type}
variable (u : Finset A) (f : Finset A → Finset A)

def descend (x : Finset A) : Finset A :=
  if _h : x ⊆ f x then x else descend (x ∩ f x)
termination_by x.card
decreasing_by
  apply Finset.card_lt_card
  exact ⟨Finset.inter_subset_left,fun h => _h (h.trans Finset.inter_subset_right)⟩

def nu := descend f u

structure Greatest (out : Finset A) : Prop where
  bounded : out ⊆ u
  fixed : Mu.clip u f out = out
  greatest : ∀ t, t ⊆ Mu.clip u f t → t ⊆ out

theorem descent (mono : Monotone f) (x : Finset A) (sub : x ⊆ u)
    (upper : Mu.clip u f x ⊆ x)
    (big : ∀ t, t ⊆ Mu.clip u f t → t ⊆ x) :
    Greatest u f (descend f x) := by
  induction x using descend.induct f with
  | case1 x done =>
    rw [descend,dite_eq_left done]
    exact ⟨sub,Finset.Subset.antisymm upper (Finset.subset_inter sub done),big⟩
  | case2 x more ih =>
    rw [descend,dite_eq_right more]
    apply ih (Finset.inter_subset_left.trans sub)
    · have h := Mu.clipMono u f mono (show x ∩ f x ⊆ x from Finset.inter_subset_left)
      exact Finset.subset_inter (h.trans upper) (h.trans Finset.inter_subset_right)
    · intro t ht
      have h := big t ht
      exact Finset.subset_inter h ((ht.trans Finset.inter_subset_right).trans (mono h))

theorem correct (mono : Monotone f) : Greatest u f (nu u f) :=
  descent u f mono u (Finset.Subset.refl _) Finset.inter_subset_left
    (fun _ h => h.trans Finset.inter_subset_left)

def dual (x : Finset A) := u \ f (u \ x)

theorem dualMono (mono : Monotone f) : Monotone (dual u f) := by
  intro x y h
  have rev : u \ y ⊆ u \ x := by
    intro a ha
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp ha).1,
      fun e => (Finset.mem_sdiff.mp ha).2 (h e)⟩
  intro a ha
  exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp ha).1,
    fun e => (Finset.mem_sdiff.mp ha).2 (mono rev e)⟩

theorem duality (mono : Monotone f) :
    nu u f = u \ Mu.mu u (dual u f) false ∅ := by
  have g := correct u f mono
  have l := Mu.correct u (dual u f) false ∅ (dualMono u f mono) (by simp) (by simp)
  let m := Mu.mu u (dual u f) false ∅
  have gm : nu u f ⊆ f (nu u f) := by
    exact (Finset.Subset.refl _ : nu u f ⊆ nu u f).trans
      (g.fixed.ge.trans Finset.inter_subset_right)
  have bound : m ⊆ u \ nu u f := by
    apply l.least
    have eq : u \ (u \ nu u f) = nu u f := by
      ext x
      have := g.bounded
      simp
      grind
    simp only [Mu.body,Mu.clip,dual,eq,Finset.empty_union]
    intro x hx
    obtain ⟨hu,no⟩ := Finset.mem_sdiff.mp (Finset.mem_inter.mp hx).2
    exact Finset.mem_sdiff.mpr ⟨hu,fun h => no (gm h)⟩
  apply Finset.Subset.antisymm
  · intro x hx
    exact Finset.mem_sdiff.mpr ⟨g.bounded hx,fun h => (Finset.mem_sdiff.mp (bound h)).2 hx⟩
  · apply g.greatest
    intro x hx
    obtain ⟨hu,hn⟩ := Finset.mem_sdiff.mp hx
    apply Finset.mem_inter.mpr
    refine ⟨hu,?_⟩
    by_contra no
    apply hn
    rw [← l.fixed]
    exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hu,Finset.mem_sdiff.mpr ⟨hu,no⟩⟩)

theorem nuLimit {v : Finset A} (sub : u ⊆ v) (mono : Monotone f) :
    nu u f ⊆ nu v f := by
  apply (correct v f mono).greatest
  have g := correct u f mono
  exact g.fixed.ge.trans (Finset.inter_subset_inter sub (Finset.Subset.refl _))

theorem muSeed {x y : Finset A} (sub : x ⊆ y) (inside : y ⊆ u) (mono : Monotone f) :
    Mu.mu u f false x ⊆ Mu.mu u f false y := by
  have l := Mu.correct u f false y mono (by simp) inside
  apply (Mu.correct u f false x mono (by simp) (sub.trans inside)).least
  exact (Finset.union_subset_union sub (Finset.Subset.refl _)).trans l.fixed.le

/-- A variable intermediate cap and a variable seed preserve positivity.
    Neither constructor promises a delta-compatible body. -/
def greatest (domain : Finset B) (input : Mu.Rule A B) (body : Mu.Rule B B) : Mu.Rule A B :=
  ⟨fun x => nu (domain ∩ input.run x) body.run,false,
    fun _ _ h => nuLimit _ _ (Finset.inter_subset_inter (Finset.Subset.refl _) (input.mono h))
      body.mono,by simp⟩

def least (domain : Finset B) (input : Mu.Rule A B) (body : Mu.Rule B B) : Mu.Rule A B :=
  ⟨fun x => Mu.mu domain body.run false (domain ∩ input.run x),false,
    fun _ _ h => muSeed _ _ (Finset.inter_subset_inter (Finset.Subset.refl _) (input.mono h))
      Finset.inter_subset_left body.mono,by simp⟩

def dualRule (body : Mu.Rule A A) : Mu.Rule A A :=
  ⟨dual u body.run,false,dualMono u body.run body.mono,by simp⟩

theorem derived (body : Mu.Rule A A) : Greatest u body.run (nu u body.run) :=
  correct u body.run body.mono

def viaDual (body : Mu.Rule A A) := u \ Mu.mu u (dualRule u body).run false ∅

/-- A safety invariant is closed under every successor. All endpoints
    must belong to the universe for relative complement to see them. -/
def safeBody (safe : A → Prop) (pred : A → Finset A) (s : Finset A) :=
  (dual u (Mu.expand pred) s).filter safe

theorem safety (safe : A → Prop) (pred : A → Finset A)
    (s : Finset A) (sub : s ⊆ u) :
    s ⊆ Mu.clip u (safeBody u safe pred) s ↔
    ∀ x ∈ s, safe x ∧ ∀ y ∈ u, x ∈ pred y → y ∈ s := by
  simp only [Finset.subset_iff,Mu.clip,safeBody,dual,Mu.expand,Finset.mem_inter,
    Finset.mem_sdiff,Finset.mem_filter,Finset.mem_biUnion] at *
  grind

theorem largestSafe (safe : A → Prop) (pred : A → Finset A) :
    let inv := nu u (safeBody u safe pred)
    (∀ x ∈ inv, safe x ∧ ∀ y ∈ u, x ∈ pred y → y ∈ inv) ∧
    ∀ s ⊆ u, (∀ x ∈ s, safe x ∧ ∀ y ∈ u, x ∈ pred y → y ∈ s) → s ⊆ inv := by
  intro inv
  have m : Monotone (safeBody u safe pred) :=
    fun _ _ h => Finset.filter_subset_filter _ (dualMono u _ (Mu.addMono (Mu.expandAdd pred)) h)
  have g := correct u _ m
  exact ⟨(safety u safe pred inv g.bounded).mp g.fixed.ge,
    fun s h hs => g.greatest s ((safety u safe pred s h).mpr hs)⟩

/-- Paths start with one edge, so a vertex is not cyclic merely because
    it is its own zero-step successor. -/
inductive Path (edges : A → Finset A) (x : A) : A → Prop where
  | first {y} : y ∈ edges x → Path edges x y
  | more {y z} : Path edges x y → z ∈ edges y → Path edges x z

variable (edges : A → Finset A)
local instance (priority := high) : DecidableEq (A × A) := fun _ _ => Classical.propDecidable _
def pairs (x : A) := (edges x).image (fun y => (x,y))
def extend (p : A × A) := (edges p.2).image (fun y => (p.1,y))
def paths (s : Finset A) := Mu.mu (u ×ˢ u) (Mu.expand (extend edges)) false
    ((u ×ˢ u) ∩ Mu.expand (pairs edges) s)
def cycleBody (s : Finset A) :=
  ((paths u edges s).filter (fun p => p.1 = p.2)).image Prod.fst

theorem cycleMono : Monotone (cycleBody u edges) := by
  intro x y h
  have a : paths u edges x ⊆ paths u edges y :=
    muSeed _ _ (Finset.inter_subset_inter (Finset.Subset.refl _)
      (Mu.addMono (Mu.expandAdd (pairs edges)) h)) Finset.inter_subset_left
      (Mu.addMono (Mu.expandAdd _))
  exact Finset.image_mono _ (Finset.filter_subset_filter _ a)

theorem pathsExact (closed : ∀ x, edges x ⊆ u) {s : Finset A} (sub : s ⊆ u) (x y : A) :
    (x,y) ∈ paths u edges s ↔ x ∈ s ∧ Path edges x y := by
  let out := paths u edges s
  have l := Mu.correct (u ×ˢ u) (Mu.expand (extend edges)) false
    ((u ×ˢ u) ∩ Mu.expand (pairs edges) s) (Mu.addMono (Mu.expandAdd _))
    (by simp) Finset.inter_subset_left
  constructor
  · let spec := (u ×ˢ u).filter (fun p => p.1 ∈ s ∧ Path edges p.1 p.2)
    have below : out ⊆ spec := by
      apply l.least
      rintro ⟨a,b⟩ h
      apply Finset.mem_filter.mpr
      rcases Finset.mem_union.mp h with init | step
      · obtain ⟨hu,hs⟩ := Finset.mem_inter.mp init
        obtain ⟨z,hz,hb⟩ := Finset.mem_biUnion.mp hs
        obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hb
        cases eq
        exact ⟨hu,hz,.first hv⟩
      · obtain ⟨hu,hs⟩ := Finset.mem_inter.mp step
        obtain ⟨⟨z,w⟩,hz,hb⟩ := Finset.mem_biUnion.mp hs
        obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hb
        cases eq
        have prev := (Finset.mem_filter.mp hz).2
        exact ⟨hu,prev.1,.more prev.2 hv⟩
    exact fun h => (Finset.mem_filter.mp (below h)).2
  · rintro ⟨hx,path⟩
    change (x,y) ∈ out
    have eq : Mu.body (u ×ˢ u) (Mu.expand (extend edges))
        ((u ×ˢ u) ∩ Mu.expand (pairs edges) s) out = out := l.fixed
    induction path with
    | first h =>
      rw [← eq]
      exact Finset.mem_union_left _ (Finset.mem_inter.mpr
        ⟨Finset.mem_product.mpr ⟨sub hx,closed _ h⟩,
        Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_image.mpr ⟨_,h,rfl⟩⟩⟩)
    | @more y z _ h ih =>
      rw [← eq]
      exact Finset.mem_union_right _ (Finset.mem_inter.mpr
        ⟨Finset.mem_product.mpr ⟨sub hx,closed _ h⟩,
        Finset.mem_biUnion.mpr ⟨(x,y),ih,Finset.mem_image.mpr ⟨_,h,rfl⟩⟩⟩)

theorem cycleMembers (closed : ∀ x, edges x ⊆ u) (x : A) :
    x ∈ nu u (cycleBody u edges) ↔ x ∈ u ∧ Path edges x x := by
  have g := correct u _ (cycleMono u edges)
  constructor
  · intro hx
    have c := (Finset.mem_inter.mp (g.fixed.ge hx)).2
    obtain ⟨⟨a,b⟩,ha,e⟩ := Finset.mem_image.mp c
    obtain ⟨path,eq⟩ := Finset.mem_filter.mp ha
    change a = b at eq
    change a = x at e
    subst b
    subst a
    exact ⟨g.bounded hx,((pathsExact u edges closed g.bounded x x).mp path).2⟩
  · rintro ⟨hx,path⟩
    have inside : ({x} : Finset A) ⊆ u := by simpa
    have post : ({x} : Finset A) ⊆ Mu.clip u (cycleBody u edges) {x} := by
      apply Finset.singleton_subset_iff.mpr
      refine Finset.mem_inter.mpr ⟨hx,Finset.mem_image.mpr ⟨(x,x),?_,rfl⟩⟩
      exact Finset.mem_filter.mpr ⟨(pathsExact u edges closed inside x x).mpr
        ⟨Finset.mem_singleton_self x,path⟩,rfl⟩
    exact g.greatest _ post (Finset.mem_singleton_self x)

variable [LinearOrder A]

theorem optimized (body : Mu.Rule A A) :
    Alternative (Mu.ordered (nu u body.run))
      (Mu.ordered (viaDual u body)) := by
  rw [duality u body.run body.mono]
  exact .written _

theorem extracted (body : Mu.Rule A A) (parent : List A → List B) :
    parent (Mu.ordered (nu u body.run)) =
    parent (Mu.ordered (viaDual u body)) :=
  sound (.context parent (optimized u body))

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.TypedGraph.Nu
