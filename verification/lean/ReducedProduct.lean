import AbstractInterpretation

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.TypedGraph.Reduced
open Attributes Abstract
open scoped Classical
variable {A F : Type}

/-- Must facts are ordered by reverse containment. Instantiate F with
    keys, dependencies, ordered inclusions or support certificates. -/
def stronger (a b : F → Prop) := ∀ f, b f → a f
def meet (a b : F → Prop) := fun f => a f ∨ b f
def join (a b : F → Prop) := fun f => a f ∧ b f

theorem mustLattice (a b c : F → Prop) :
    (stronger (join a b) c ↔ stronger a c ∧ stronger b c) ∧
    (stronger c (meet a b) ↔ stronger c a ∧ stronger c b) := by
  unfold stronger meet join
  grind

section Range
variable [LinearOrder A]
def convex (p : A → Prop) := ∀ x y z, p x → p z → x ≤ y → y ≤ z → p y
def below (a b : A → Prop) := ∀ x, a x → b x
def hull (p q : A → Prop) := fun y =>
  ∃ x z, (p x ∨ q x) ∧ (p z ∨ q z) ∧ x ≤ y ∧ y ≤ z
def inter (p q : A → Prop) := fun y => p y ∧ q y

theorem intervals (p q r : A → Prop) (hp : convex p) (hq : convex q) (hr : convex r) :
    convex (hull p q) ∧ convex (inter p q) ∧
    (below (hull p q) r ↔ below p r ∧ below q r) ∧
    (below r (inter p q) ↔ below r p ∧ below r q) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro x y z ⟨a,_,ha,_,ax,_⟩ ⟨_,b,_,hb,_,zb⟩ xy yz
    exact ⟨a,b,ha,hb,ax.trans xy,yz.trans zb⟩
  · exact fun x y z a b l h =>
      ⟨hp x y z a.1 b.1 l h,hq x y z a.2 b.2 l h⟩
  · constructor
    · exact fun h => ⟨fun x a => h x ⟨x,x,.inl a,.inl a,le_rfl,le_rfl⟩,
        fun x b => h x ⟨x,x,.inr b,.inr b,le_rfl,le_rfl⟩⟩
    · rintro ⟨a,b⟩ y ⟨x,z,hx,hz,l,u⟩
      exact hr x y z (hx.elim (a x) (b x)) (hz.elim (a z) (b z)) l u
  · unfold below inter; grind

theorem endpoints (l h a b x : A) (ok : l ≤ h) (ok' : a ≤ b) :
    (hull (fun y => l ≤ y ∧ y ≤ h) (fun y => a ≤ y ∧ y ≤ b) x ↔
      min l a ≤ x ∧ x ≤ max h b) ∧
    (inter (fun y => l ≤ y ∧ y ≤ h) (fun y => a ≤ y ∧ y ≤ b) x ↔
      max l a ≤ x ∧ x ≤ min h b) := by
  constructor
  · constructor
    · rintro ⟨y,z,hy,hz,ly,hz'⟩
      simp only [min_le_iff,le_max_iff]
      grind
    · rintro ⟨hx,hy⟩
      refine ⟨min l a,max h b,?_,?_,hx,hy⟩
      · rcases le_total l a with e|e
        · exact Or.inl (by simp [min_eq_left e,ok])
        · exact Or.inr (by simp [min_eq_right e,ok'])
      · rcases le_total h b with e|e
        · exact Or.inr (by simp [max_eq_right e,ok'])
        · exact Or.inl (by simp [max_eq_left e,ok])
  · simp only [inter,max_le_iff,le_min_iff]; grind
end Range

abbrev Ids := Finset Nat
def project (s : Ids) (x : Row A) := fun i : s => x i
def Key (s : Ids) (xs : List (Row A)) := (xs.map (project s)).Nodup
def Inc (pairs : List (Nat × Nat)) (xs : List (Row A)) :=
  ∀ x ∈ xs, ∃ y ∈ xs, ∀ ij ∈ pairs, x ij.1 = y ij.2
def Reads (s : Ids) (i : Nat) (xs : List (Row A)) :=
  ∃ f : Row A → A, Supported s f ∧ ∀ x ∈ xs, x i = f x

/-- The six components are conjoined on one ordered witness list. -/
structure State (A : Type) where
  card : Card
  ranges : Nat → A → Prop
  keys : Ids → Prop
  fds : Ids × Ids → Prop
  inclusions : List (Nat × Nat) → Prop
  supports : Ids × Nat → Prop

def gamma (a : State A) (xs : List (Row A)) :=
  represents a.card xs ∧
  (∀ x ∈ xs, ∀ i, a.ranges i (x i)) ∧
  (∀ k, a.keys k → Key k xs) ∧
  (∀ d, a.fds d → Functional.Determines xs d.1 d.2) ∧
  (∀ p, a.inclusions p → Inc p xs) ∧
  (∀ s, a.supports s → Reads s.1 s.2 xs)

variable {a : State A} {xs : List (Row A)}
theorem supportFD (h : gamma a xs) {s : Ids} {i : Nat} (r : a.supports (s,i)) :
    Functional.Determines xs s {i} := by
  obtain ⟨f,u,v⟩ := h.2.2.2.2.2 _ r
  intro x hx y hy eq j hj
  obtain rfl := Finset.mem_singleton.mp hj
  exact (v x hx).trans ((u x y eq).trans (v y hy).symm)

theorem inheritBound (h : gamma a xs) {p} (inc : a.inclusions p) {i j}
    (mem : (i,j) ∈ p) : ∀ x ∈ xs, a.ranges j (x i) := by
  intro x hx
  obtain ⟨y,hy,e⟩ := h.2.2.2.2.1 p inc x hx
  rw [show x i = y j from e _ mem]
  exact h.2.1 y hy j

theorem constantFD (h : gamma a xs) {i} (single : ∀ x y, a.ranges i x → a.ranges i y → x = y) :
    Functional.Determines xs ∅ {i} := by
  intro x hx y hy _ j hj
  obtain rfl := Finset.mem_singleton.mp hj
  exact single _ _ (h.2.1 x hx j) (h.2.1 y hy j)

theorem emptyBound (h : gamma a xs) {i} (bad : ∀ x, ¬a.ranges i x) :
    represents (glb a.card onlyEmpty) xs := by
  cases xs with
  | nil => exact ⟨h.1,rfl⟩
  | cons x xs => exact False.elim (bad _ (h.2.1 x (by simp) i))

theorem constantKey (h : gamma a xs) {k : Ids} (key : a.keys k)
    (constant : Functional.Determines xs ∅ k) :
    represents (glb a.card atMostOne) xs := by
  apply uniqueReduction xs (project k) (h.2.2.1 k key) _ h.1
  intro x hx y hy
  funext i
  exact constant x hx y hy (by simp) _ i.property

theorem emptyKey (h : gamma a xs) (few : le a.card atMostOne) : Key ∅ xs :=
  maskKey h.1 few _

def productMeet (a b : State A) : State A where
  card := glb a.card b.card
  ranges := fun i => inter (a.ranges i) (b.ranges i)
  keys := meet a.keys b.keys
  fds := meet a.fds b.fds
  inclusions := meet a.inclusions b.inclusions
  supports := meet a.supports b.supports

def productJoin [LinearOrder A] (a b : State A) : State A where
  card := lub a.card b.card
  ranges := fun i => hull (a.ranges i) (b.ranges i)
  keys := join a.keys b.keys
  fds := join a.fds b.fds
  inclusions := join a.inclusions b.inclusions
  supports := join a.supports b.supports

theorem meetExact {b : State A} :
    gamma (productMeet a b) xs ↔ gamma a xs ∧ gamma b xs := by
  simp only [gamma,productMeet,represents,glb,inter,meet]
  grind

theorem joinSound [LinearOrder A] {b : State A} (h : gamma a xs ∨ gamma b xs) :
    gamma (productJoin a b) xs := by
  have hr : ∀ x ∈ xs, ∀ i, a.ranges i (x i) ∨ b.ranges i (x i) := by
    intro x hx i
    exact h.elim (fun u => .inl (u.2.1 x hx i)) (fun u => .inr (u.2.1 x hx i))
  refine ⟨?_,fun x hx i => ⟨_,_,hr x hx i,hr x hx i,le_rfl,le_rfl⟩,?_⟩
  · exact h.elim (fun u => Or.inl u.1) (fun u => Or.inr u.1)
  · simp only [gamma,productJoin,join] at *
    grind

/-- A trace strengthens a component only by an entailed constraint. -/
inductive Trace : State A → State A → Prop where
  | start (a : State A) : Trace a a
  | chain {a b c} : Trace a b → Trace b c → Trace a c
  | fd {a : State A} (s t : Ids)
      (law : ∀ xs, gamma a xs → Functional.Determines xs s t) :
      Trace a {a with fds := fun u => a.fds u ∨ u = (s,t)}
  | bound {a : State A} (i j : Nat)
      (law : ∀ xs, gamma a xs → ∀ x ∈ xs, a.ranges j (x i)) :
      Trace a {a with ranges := fun k v => a.ranges k v ∧ (k = i → a.ranges j v)}
  | card {a : State A} (p : Card)
      (law : ∀ xs, gamma a xs → represents (glb a.card p) xs) :
      Trace a {a with card := glb a.card p}
  | key {a : State A} (k : Ids) (law : ∀ xs, gamma a xs → Key k xs) :
      Trace a {a with keys := fun u => a.keys u ∨ u = k}

theorem preserves {b : State A} (t : Trace a b) : gamma a xs ↔ gamma b xs := by
  induction t with
  | start => rfl
  | chain _ _ u v => exact u.trans v
  | fd s t law =>
    constructor
    · intro h
      have := law xs h
      simp only [gamma] at *
      grind
    · simp only [gamma]; grind
  | bound i j law =>
    constructor
    · intro h
      have := law xs h
      simp only [gamma] at *
      grind
    · simp only [gamma]; grind
  | card p law =>
    constructor
    · intro h
      exact ⟨law xs h,h.2⟩
    · exact fun h => ⟨h.1.1,h.2⟩
  | key k law =>
    constructor
    · intro h
      have := law xs h
      simp only [gamma] at *
      grind
    · simp only [gamma]; grind

theorem propagate {p} (inc : a.inclusions p) {i j} (mem : (i,j) ∈ p) :
    Trace a {a with ranges := fun k v => a.ranges k v ∧ (k = i → a.ranges j v)} :=
  .bound i j (fun _ h => inheritBound h inc mem)

theorem deriveFD {s : Ids} {i : Nat} (r : a.supports (s,i)) :
    Trace a {a with fds := fun u => a.fds u ∨ u = (s,{i})} :=
  .fd s {i} (fun _ h => supportFD h r)

theorem optimize {b : State A} (t : Trace a b) (h : gamma a xs)
    {candidate : List (Row A)} (e : Alternative xs candidate) :
    xs = candidate ∧ gamma b candidate := by
  rw [← sound e]
  exact ⟨rfl,(preserves t).mp h⟩

theorem skipProjectedDistinct [LinearOrder F] {b : State A} (t : Trace a b)
    (h : gamma a xs) (few : le b.card atMostOne) (f : Row A → F) :
    Alternative (Planner.FunctionLaws.stableDistinct (xs.map f)) (xs.map f) :=
  Propagation.skipUnique (maskKey ((preserves t).mp h).1 few f)

/-- Finite evidence for the constant-column worklist. -/
inductive Constants (a : State A) : Ids → Prop where
  | start : Constants a ∅
  | single {s i} : Constants a s →
      (∀ x y, a.ranges i x → a.ranges i y → x = y) → Constants a (s ∪ {i})
  | fd {s l r} : Constants a s → a.fds (l,r) → l ⊆ s → Constants a (s ∪ r)

theorem constantsSound {s} (trace : Constants a s) (h : gamma a xs) :
    Functional.Determines xs ∅ s := by
  induction trace with
  | start => exact fun _ _ _ _ e => e
  | single _ rule ih =>
    intro x hx y hy e i hi
    rcases Finset.mem_union.mp hi with left|right
    · exact ih x hx y hy e i left
    · exact constantFD h rule x hx y hy e i right
  | fd _ rule sub ih =>
    intro x hx y hy e i hi
    have same := ih x hx y hy e
    rcases Finset.mem_union.mp hi with left|right
    · exact same i left
    · exact h.2.2.2.1 _ rule x hx y hy (fun j hj => same j (sub hj)) i right

theorem shrink {s k} (c : Constants a s) (key : a.keys k) (sub : k ⊆ s) :
    Trace a {a with card := glb a.card atMostOne} := by
  apply Trace.card
  intro rows h
  exact constantKey h key (fun x hx y hy e i hi => constantsSound c h x hx y hy e i (sub hi))

theorem reducedGroup {b : State A} (t : Trace a b) (h : gamma a xs)
    {s k} (c : Constants b s) (key : b.keys k) (sub : k ⊆ s)
    [LinearOrder F] (f : Row A → F) :
    Alternative (Planner.Typed.groups f xs) (Functional.singletonGroups xs f) := by
  have v := (preserves (Trace.chain t (shrink c key sub))).mp h
  exact Alternative.singletonKeys xs f (maskKey v.1 (fun _ ok => ok.2) f)

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.TypedGraph.Reduced
