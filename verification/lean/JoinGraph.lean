import JoinOrder

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Planner.Graph
open Classical
noncomputable section

abbrev Row := Nat → Nat
abbrev Mask := Finset Nat
/-- Conjunction of all directed predicates between two slots. Absent
    edges are True. Values are occurrence positions, not payloads. -/
abbrev Edges := Nat → Nat → Nat → Nat → Prop

inductive Tree where
  | leaf (slot : Nat)
  | branch (l r : Tree)

def slots : Tree → Mask
  | .leaf i => {i}
  | .branch l r => slots l ∪ slots r

def legal : Tree → Prop
  | .leaf _ => True
  | .branch l r => legal l ∧ legal r ∧ Disjoint (slots l) (slots r)

def combine (a : Mask) (x y : Row) : Row := fun i => if i ∈ a then x i else y i
def project (a : Mask) (x : Row) : Row := fun i => if i ∈ a then x i else 0

variable (n : Nat → Nat) (e : Edges)

def across (a b : Mask) (x : Row) :=
  ∀ i j, (i ∈ a ∧ j ∈ b) ∨ (i ∈ b ∧ j ∈ a) → e i j (x i) (x j)

def valid (a : Mask) (x : Row) :=
  (∀ i, i ∈ a → x i < n i) ∧ (∀ i, i ∉ a → x i = 0) ∧
  ∀ i j, i ∈ a → j ∈ a → i ≠ j → e i j (x i) (x j)

/-- A fixed list of crossing projections gives exactly the conjunction,
    including the empty cut (Cartesian product) and parallel edges. -/
theorem composite {E K : Type} (cut : List E) (left right : E → K) :
    cut.map left = cut.map right ↔ ∀ edge ∈ cut, left edge = right edge := by
  induction cut with
  | nil => simp
  | cons e es ih => simp [ih]

/-- No two distinct pairs of valid child occurrences collapse when
    projecting their product back to a single position vector. -/
theorem unique_pair {a b : Mask} (d : Disjoint a b) {x y u v : Row}
    (hx : valid n e a x) (hy : valid n e b y)
    (hu : valid n e a u) (hv : valid n e b v)
    (eq : combine a x y = combine a u v) : x = u ∧ y = v := by
  constructor
  · funext i
    by_cases hi : i ∈ a
    · simpa [combine,hi] using congrFun eq i
    · rw [hx.2.1 i hi, hu.2.1 i hi]
  · funext i
    by_cases hi : i ∈ a
    · have out := Finset.disjoint_left.mp d hi
      rw [hy.2.1 i out,hv.2.1 i out]
    · simpa [combine,hi] using congrFun eq i

def eval : Tree → Finset Row
  | .leaf i => (Finset.range (n i)).image fun k j => if j = i then k else 0
  | .branch l r =>
    (((eval l) ×ˢ (eval r)).image fun p => combine (slots l) p.1 p.2).filter
      (across e (slots l) (slots r))

theorem restrict_valid {a b : Mask} {x : Row} (sub : a ⊆ b) (h : valid n e b x) :
    valid n e a (project a x) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i j hi hj ne => ?_⟩
  · simpa [project,hi] using h.1 i (sub hi)
  · simp [project,hi]
  · simpa [project,hi,hj] using h.2.2 i j (sub hi) (sub hj) ne

theorem union_valid {a b : Mask} {x y : Row} (d : Disjoint a b)
    (hx : valid n e a x) (hy : valid n e b y)
    (cross : across e a b (combine a x y)) : valid n e (a ∪ b) (combine a x y) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i j hi hj ne => ?_⟩
  · rcases Finset.mem_union.mp hi with h|h
    · simpa [combine,h] using hx.1 i h
    · simpa [combine,Finset.disjoint_left.mp d.symm h] using hy.1 i h
  · simp only [Finset.mem_union,not_or] at hi
    simp [combine,hi.1,hy.2.1 i hi.2]
  · rcases Finset.mem_union.mp hi with ha|hb <;> rcases Finset.mem_union.mp hj with hc|hd
    · simpa [combine,ha,hc] using hx.2.2 i j ha hc ne
    · exact cross i j (.inl ⟨ha,hd⟩)
    · exact cross i j (.inr ⟨hb,hc⟩)
    · simpa [combine,Finset.disjoint_left.mp d.symm hb,Finset.disjoint_left.mp d.symm hd]
        using hy.2.2 i j hb hd ne

theorem complete (t : Tree) (ok : legal t) (x : Row) :
    x ∈ eval n e t ↔ valid n e (slots t) x := by
  induction t generalizing x with
  | leaf i =>
    simp only [eval,slots,Finset.mem_image,Finset.mem_range]
    constructor
    · rintro ⟨k,hk,rfl⟩
      simp [valid,hk]; grind
    · intro h
      refine ⟨x i,h.1 i (by simp),?_⟩
      funext j
      by_cases hj : j = i
      · simp [hj]
      · simp [hj,h.2.1 j (by simpa using hj)]
  | branch l r il ir =>
    obtain ⟨hl,hr,d⟩ := ok
    simp only [slots,eval,Finset.mem_filter,Finset.mem_image,Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩,cross⟩
      exact union_valid n e d ((il hl a).mp ha) ((ir hr b).mp hb) cross
    · intro h
      constructor
      · refine ⟨(project (slots l) x,project (slots r) x),⟨?_,?_⟩,?_⟩
        · exact (il hl _).mpr (restrict_valid n e Finset.subset_union_left h)
        · exact (ir hr _).mpr (restrict_valid n e Finset.subset_union_right h)
        · funext j
          by_cases a : j ∈ slots l
          · simp [combine,project,a]
          by_cases b : j ∈ slots r
          · simp [combine,project,a,b]
          simp [combine,project,a,b,h.2.1 j (by simp [a,b])]
      · intro i j step
        have dis := Finset.disjoint_left.mp d
        apply h.2.2 i j <;> grind

/-- Slot equality allows arbitrary leaf permutations and reassociations.
    Finset elements are full occurrence assignments, so duplicate values
    in distinct positions are never collapsed. -/
theorem same_tree_result (p q : Tree) (hp : legal p) (hq : legal q)
    (same : slots p = slots q) : eval n e p = eval n e q := by
  ext x
  rw [complete n e p hp, complete n e q hq,same]

def output (cols : List Nat) (t : Tree) :=
  JoinOrdering.canonical ((eval n e t).toList.map fun x => cols.map x)

theorem same_ordered_output (cols : List Nat) (p q : Tree) (hp : legal p) (hq : legal q)
    (same : slots p = slots q) : output n e cols p = output n e cols q := by
  unfold output
  rw [same_tree_result n e p q hp hq same]

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Planner.Graph
