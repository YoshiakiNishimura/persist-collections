import ReducedProduct

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.TypedGraph.FixedPoint
open scoped Classical
open Reduced
variable {D X : Type}

/-- The comparison is a sufficient, decidable test for concrete inclusion.
    Proposals need not be monotone. A failed check cannot license a rewrite. -/
structure Engine (D : Type) where
  seed : D
  top : D
  step : D → D
  covers : D → D → Bool
  grow : Nat → D → D → D
  refine : D → D → D

variable (e : Engine D)

def closed (a : D) := e.covers a e.seed && e.covers a (e.step a)

noncomputable def narrow : Nat → D → D
  | 0, a => a
  | n+1, a =>
    let b := e.refine a (e.step a)
    if b ≠ a ∧ e.covers a b ∧ closed e b then narrow n b else a

noncomputable def solve (rounds : Nat) : Nat → Nat → D → D
  | 0, _, _ => e.top
  | n+1, i, a =>
    if closed e a then narrow e rounds a else
    let b := e.grow i a (e.step a)
    if e.covers b a && e.covers b (e.step a) then solve rounds n (i+1) b else e.top

theorem narrowClosed (n : Nat) (a : D) (ok : closed e a) :
    closed e (narrow e n a) := by
  induction n generalizing a with
  | zero => exact ok
  | succ n ih =>
    rw [narrow]
    split
    · rename_i h; exact ih _ h.2.2
    · exact ok

theorem checked (m n i : Nat) (a : D) (top : closed e e.top) :
    closed e (solve e m n i a) := by
  induction n generalizing a i with
  | zero => exact top
  | succ n ih =>
    rw [solve]
    split
    · exact narrowClosed e m a (by assumption)
    · dsimp only
      split
      · exact ih _ _
      · exact top

inductive Reach (edge : X → X → Prop) (s : X) : X → Prop where
  | root : Reach edge s s
  | follow {x y} : Reach edge s x → edge x y → Reach edge s y

variable {edge : X → X → Prop} {s : X}

/-- Every depth of concrete recursion is covered, regardless of fuel. -/
theorem invariant (γ : D → X → Prop)
    (cover : ∀ a b, e.covers a b → ∀ x, γ b x → γ a x)
    (step : ∀ a x y, γ a x → edge x y → γ (e.step a) y)
    (seed : γ e.seed s) (top : closed e e.top) (m n : Nat)
    {v : X} (path : Reach edge s v) : γ (solve e m n 0 e.seed) v := by
  obtain ⟨base,post⟩ := Bool.and_eq_true_iff.mp (checked e m n 0 e.seed top)
  induction path with
  | root => exact cover _ _ base _ seed
  | follow _ xy ih => exact cover _ _ post _ (step _ _ _ ih xy)

/-- Finite set saturation: one successful discovery strictly lowers the
    number of unseen vertices. The choice of discovery order is immaterial. -/
def New (edge : X → X → Prop) (seen : Finset X) (y : X) :=
  y ∉ seen ∧ ∃ x ∈ seen, edge x y

noncomputable def saturate (edge : X → X → Prop) (vertices seen : Finset X) : Finset X :=
  if h : ∃ y, y ∈ vertices ∧ New edge seen y then
    saturate edge vertices (insert (Classical.choose h) seen)
  else seen
termination_by (vertices \ seen).card
decreasing_by
  have hy := Classical.choose_spec h
  apply Finset.card_lt_card
  constructor
  · intro z hz
    simp only [Finset.mem_sdiff,Finset.mem_insert] at *
    grind
  · intro sub
    have := sub (show Classical.choose h ∈ vertices \ seen from
      Finset.mem_sdiff.mpr ⟨hy.1,hy.2.1⟩)
    simp at this

theorem exactSet (u seen : Finset X)
    (finite : ∀ x y, edge x y → y ∈ u)
    (root : s ∈ seen) (safe : ∀ x ∈ seen, Reach edge s x) :
    ∀ y, y ∈ saturate edge u seen ↔ Reach edge s y := by
  induction seen using saturate.induct edge u with
  | case1 seen h ih =>
    rw [saturate, dite_eq_left h]
    apply ih (by simp [root])
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | mem
    · obtain ⟨x,hx,xy⟩ := (Classical.choose_spec h).2.2
      exact .follow (safe x hx) xy
    · exact safe y mem
  | case2 seen h =>
    rw [saturate, dite_eq_right h]
    intro y
    refine ⟨safe y,?_⟩
    intro path
    induction path with
    | root => exact root
    | @follow x y _ xy ih =>
      by_contra missing
      exact h ⟨y,finite x y xy,missing,x,ih,xy⟩

open Attributes Abstract

def Contains (a b : State X) :=
  le b.card a.card ∧ (∀ i v, b.ranges i v → a.ranges i v) ∧
  stronger b.keys a.keys ∧ stronger b.fds a.fds ∧
  stronger b.inclusions a.inclusions ∧ stronger b.supports a.supports

theorem containsSound {a b : State X} (ok : Contains a b) {xs} (h : gamma b xs) :
    gamma a xs :=
  ⟨ok.1 _ h.1, fun x hx i => ok.2.1 i _ (h.2.1 x hx i),
   fun k hk => h.2.2.1 k (ok.2.2.1 _ hk),
   fun d hd => h.2.2.2.1 d (ok.2.2.2.1 _ hd),
   fun p hp => h.2.2.2.2.1 p (ok.2.2.2.2.1 _ hp),
   fun r hr => h.2.2.2.2.2 r (ok.2.2.2.2.2 _ hr)⟩

def unknown : State X := ⟨fun _ => True, fun _ _ => True,
  fun _ => False,fun _ => False,fun _ => False,fun _ => False⟩

theorem topContains (a : State X) : Contains unknown a := by
  simp [Contains,unknown,le,stronger]

variable [LinearOrder X]

noncomputable def widen (a b : State X) : State X :=
  {productJoin a b with ranges := fun i =>
    if (∀ x, b.ranges i x → a.ranges i x) then a.ranges i else fun _ => True}

theorem widenSound {a b c : State X} {xs}
    (trace : Trace (widen a b) c) (h : gamma a xs ∨ gamma b xs) : gamma c xs := by
  apply (preserves trace).mp
  have both := joinSound h
  refine ⟨both.1,?_,both.2.2⟩
  intro x hx i
  simp only [widen]
  split
  · rename_i sub
    exact h.elim (fun u => u.2.1 x hx i) (fun u => sub _ (u.2.1 x hx i))
  · trivial

omit [LinearOrder X] in
theorem narrowSound {a b c : State X} {xs}
    (trace : Trace (productMeet a b) c) :
    gamma c xs ↔ gamma a xs ∧ gamma b xs :=
  (preserves trace).symm.trans meetExact

/-- A vertex is one logical row. Its size does not describe the final result. -/
def vertex (p : X → Prop) : State X :=
  ⟨fun t => t = .one,fun _ => p,fun k => k = ∅,
   fun d => d = (∅,{0}),fun _ => False,fun _ => False⟩

def holds (a : State X) (x : X) := gamma a [fun _ => x]

omit [LinearOrder X] in
theorem point {p : X → Prop} {x : X} (h : p x) : holds (vertex p) x := by
  simp [holds,gamma,vertex,represents,size,Key,Functional.Determines,h]

def image (edge : X → X → Prop) (a : State X) : State X :=
  vertex (fun v => ∃ x y l u, a.ranges 0 x ∧ a.ranges 0 y ∧ edge x l ∧ edge y u ∧ l ≤ v ∧ v ≤ u)

theorem edgeSound (a : State X) (x y : X) (h : holds a x) (xy : edge x y) :
    holds (image edge a) y := by
  have hx : a.ranges 0 x := h.2.1 (fun _ => x) (by simp) 0
  exact point ⟨x,x,y,y,hx,hx,xy,xy,le_rfl,le_rfl⟩

noncomputable def engine (edge : X → X → Prop) (s : X) (delay : Nat)
    (ρ : State X → State X) : Engine (State X) :=
  { seed := vertex (· = s)
    top := unknown
    step := image edge
    covers := fun a b => decide (Contains a b)
    grow := fun i a b => ρ (if i < delay then productJoin a b else widen a b)
    refine := fun a b => ρ (productMeet a (ρ (productJoin (vertex (· = s)) b))) }

noncomputable def output (edge : X → X → Prop) (s : X) (u : Finset X) :=
  (saturate edge u {s}).toList.mergeSort (fun a b => decide (a ≤ b))

theorem outputExact {u : Finset X} (finite : ∀ x y, edge x y → y ∈ u) (v : X) :
    v ∈ output edge s u ↔ Reach edge s v := by
  rw [output,List.mem_mergeSort,Finset.mem_toList]
  exact exactSet u {s} finite (by simp) (by simp [Reach.root]) v

theorem resultSound {u : Finset X} (finite : ∀ x y, edge x y → y ∈ u)
    (s : X) (delay m n : Nat) (ρ : State X → State X) :
    let model := engine edge s delay ρ
    ∀ v ∈ output edge s u, (solve model m n 0 model.seed).ranges 0 v := by
  intro model v hv
  have top : closed model model.top := by
    simp [model,closed,engine,topContains]
  have cert : holds (solve model m n 0 model.seed) v :=
    invariant model holds
      (fun _ _ h _ g => containsSound (of_decide_eq_true h) g)
      (fun a x y h xy => edgeSound a x y h xy)
      (point (rfl : s = s)) top m n ((outputExact finite v).mp hv)
  exact cert.2.1 (fun _ => v) (by simp) 0

theorem outputUnique (s : X) (u : Finset X) : (output edge s u).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)

/-- For any delay and budgets, the invariant can erase a redundant
    range check and the ordered distinct without changing the list. -/
theorem optimizedReach {u : Finset X} (finite : ∀ x y, edge x y → y ∈ u)
    (s : X) (delay m n : Nat) (ρ : State X → State X) (l h : X) :
    let model := engine edge s delay ρ
    let bounds := (solve model m n 0 model.seed).ranges 0
    let rows := output edge s u
    (∀ v, bounds v → l ≤ v ∧ v ≤ h) →
      Alternative (Planner.FunctionLaws.stableDistinct
        (rows.filter (Constraint.within id l h))) rows := by
  intro model bounds rows guard
  have ok : Constraint.Bounded rows id l h :=
    fun v hv => guard v (resultSound finite s delay m n ρ v hv)
  exact Alternative.trans
    (Alternative.context Planner.FunctionLaws.stableDistinct
      (Alternative.skipRange ok le_rfl le_rfl))
    (Propagation.skipUnique (outputUnique s u))

theorem disjointReach {u : Finset X} (finite : ∀ x y, edge x y → y ∈ u)
    (s : X) (delay m n : Nat) (ρ : State X → State X) (l h i j : X) :
    let model := engine edge s delay ρ
    let bounds := (solve model m n 0 model.seed).ranges 0
    (∀ v, bounds v → l ≤ v ∧ v ≤ h) → (h < l ∨ h < i ∨ j < l) →
      Alternative ((output edge s u).filter (Constraint.within id i j)) [] := by
  intro model bounds guard disjoint
  have ok : Constraint.Bounded (output edge s u) id l h :=
    fun v hv => guard v (resultSound finite s delay m n ρ v hv)
  exact Alternative.emptyRange ok disjoint

/-- For the one-column vertex abstraction widening alone stabilizes:
    an escaping successor drops the bound, and every subsequent
    vertex image fits. This argument does not use a fuel limit. -/
theorem vertexWidenStable (p q : X → Prop)
    (escapes : ¬ Contains (vertex p) (vertex q)) (r : X → Prop) :
    Contains (widen (vertex p) (vertex q)) (vertex r) := by
  have no : ¬ ∀ v, q v → p v := by
    intro sub
    exact escapes ⟨fun _ h => h,fun _ => sub,fun _ h => h,fun _ h => h,
      fun _ h => h,fun _ h => h⟩
  simp [Contains,widen,vertex,productJoin,le,lub,stronger,Reduced.join,no]

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.TypedGraph.FixedPoint
