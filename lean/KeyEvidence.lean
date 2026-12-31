-- Handwritten semantics for first-component keys. Occurrences are significant.
namespace KeyEvidence
variable {A B C : Type}
abbrev Rows (V : Type) := List (Nat × V)
def Sorted (xs : Rows A) := xs.Pairwise (fun a b => a.1 ≤ b.1)
def Strict (xs : Rows A) := xs.Pairwise (fun a b => a.1 < b.1)

theorem restrictFold {xs : Rows (List A)} (h : Strict xs)
    (p : Nat × List A → Bool) (step : B → A → B) (init : B) :
    Strict ((xs.filter p).map fun x => (x.1, x.2.foldl step init)) :=
  List.pairwise_map.mpr (List.Pairwise.filter p h)

def seek (k : Nat) (ys : Rows B) := ys.dropWhile (fun y => decide (y.1 < k))
def hits (k : Nat) (ys : Rows B) := ys.filter (fun y => decide (y.1 = k))

theorem keep {i k : Nat} (h : i ≤ k) (ys : Rows B) :
    hits k (seek i ys) = hits k ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    by_cases lt : y.1 < i
    · have ne : y.1 ≠ k := by omega
      simpa [seek, hits, lt, ne] using ih
    · simp [seek, lt]

theorem run (k : Nat) (ys : Rows B) (h : Sorted ys) :
    (seek k ys).takeWhile (fun y => decide (y.1 = k)) = hits k ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨lo, tail⟩ := List.pairwise_cons.mp h
    by_cases lt : y.1 < k
    · simpa [seek, hits, lt, Nat.ne_of_lt lt] using ih tail
    by_cases eq : y.1 = k
    · have same : seek k ys = ys := by
        cases ys with
        | nil => rfl
        | cons z zs =>
          have hz := lo z (by simp)
          have no : ¬z.1 < k := by omega
          simp [seek, no]
      have rest := ih tail
      rw [same] at rest
      simpa [seek, hits, lt, eq] using rest
    · have empty : hits k ys = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro z hz
        have bound := lo z hz
        simp
        omega
      simp [seek, lt, eq, hits] at empty ⊢
      exact empty

def block (x : Nat × A) (ys : Rows B) : Rows (A × B) :=
  (hits x.1 ys).map fun y => (x.1,x.2,y.2)
def spec (xs : Rows A) (ys : Rows B) := xs.flatMap (fun x => block x ys)

def merge : Rows A → Rows B → Rows (A × B)
  | [], _ => []
  | x::xs, ys =>
    let rest := seek x.1 ys
    ((rest.takeWhile (fun y => decide (y.1 = x.1))).map fun y => (x.1,x.2,y.2)) ++
      merge xs rest

theorem merge_eq (xs : Rows A) (ys : Rows B) (hx : Sorted xs) (hy : Sorted ys) :
    merge xs ys = spec xs ys := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨lo, tail⟩ := List.pairwise_cons.mp hx
    have hs : Sorted (seek x.1 ys) := List.Pairwise.sublist (List.dropWhile_sublist ..) hy
    simp only [merge, run _ _ hy, ih _ tail hs, spec, List.flatMap_cons, block]
    congr 1
    have same (zs : Rows A) (hl : ∀ z ∈ zs, x.1 ≤ z.1) : spec zs (seek x.1 ys) = spec zs ys := by
      induction zs with
      | nil => rfl
      | cons z zs rec =>
        change block z _ ++ spec zs _ = block z _ ++ spec zs _
        rw [rec (fun w hw => hl w (by simp [hw]))]
        simp only [block, keep (hl z (by simp))]
    exact same xs lo

private theorem block_key (x : Nat × A) (ys : Rows B) (a : Nat × A × B)
    (ha : a ∈ block x ys) : a.1 = x.1 := by
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha
  rfl

theorem preserves (r : Nat → Nat → Prop) (xs : Rows A) (ys : Rows B)
    (hx : xs.Pairwise fun a b => r a.1 b.1)
    (hy : ys.Pairwise fun a b => r a.1 b.1) :
    (spec xs ys).Pairwise fun a b => r a.1 b.1 := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    obtain ⟨lo, tail⟩ := List.pairwise_cons.mp hx
    change List.Pairwise _ (block x ys ++ spec xs ys)
    refine List.pairwise_append.mpr ⟨?_, ih tail, ?_⟩
    · apply List.pairwise_map.mpr
      have h : (hits x.1 ys).Pairwise (fun a b => r a.1 b.1) := List.Pairwise.filter _ hy
      apply h.imp_of_mem
      intro a b ha hb hab
      have ea : a.1 = x.1 := of_decide_eq_true (List.mem_filter.mp ha).2
      have eb : b.1 = x.1 := of_decide_eq_true (List.mem_filter.mp hb).2
      simpa [ea, eb] using hab
    · intro a ha b hb
      obtain ⟨z, hz, h⟩ := List.mem_flatMap.mp hb
      rw [block_key x ys a ha, block_key z ys b h]
      exact lo z hz

theorem merge_strict (xs : Rows A) (ys : Rows B) (hx : Strict xs) (hy : Strict ys) :
    Strict (merge xs ys) := by
  rw [merge_eq xs ys (List.Pairwise.imp Nat.le_of_lt hx) (List.Pairwise.imp Nat.le_of_lt hy)]
  exact preserves (· < ·) xs ys hx hy

-- Model the retained right run independently of physical cursor positions.
def cached (ys : Rows B) : Rows A → Option Nat → Rows B → Rows (A × B)
  | [], _, _ => []
  | x::xs, prior, buf =>
    let group := if prior = some x.1 then buf else
      (seek x.1 ys).takeWhile (fun y => decide (y.1 = x.1))
    group.map (fun y => (x.1,x.2,y.2)) ++ cached ys xs (some x.1) group

theorem cached_spec (xs : Rows A) (ys : Rows B) (hy : Sorted ys)
    (prior : Option Nat) (buf : Rows B)
    (valid : ∀ k, prior = some k → buf = hits k ys) :
    cached ys xs prior buf = spec xs ys := by
  induction xs generalizing prior buf with
  | nil => rfl
  | cons x xs ih =>
    have h : (if prior = some x.1 then buf else
        (seek x.1 ys).takeWhile (fun y => decide (y.1 = x.1))) = hits x.1 ys := by
      split
      · exact valid _ ‹_›
      · exact run _ _ hy
    simp only [cached, h]
    rw [ih _ _ (by intro k hk; cases hk; rfl)]
    rfl

theorem cached_merge (xs : Rows A) (ys : Rows B) (hx : Sorted xs) (hy : Sorted ys) :
    cached ys xs none [] = merge xs ys := by
  rw [cached_spec xs ys hy none [] (by simp), merge_eq xs ys hx hy]

-- A validated nonempty prefix ends at x. The next decoded leaf starts
-- at y. A single comparison suffices for extending the stream invariant.
theorem leaf_boundary (pre tail : Rows A) (x y : Nat × A)
    (left : Strict (pre ++ [x])) (right : Strict (y :: tail)) :
    Strict ((pre ++ [x]) ++ (y :: tail)) ↔ x.1 < y.1 := by
  constructor
  · intro h
    exact (List.pairwise_append.mp h).2.2 x (by simp) y (by simp)
  · intro h
    refine List.pairwise_append.mpr ⟨left, right, ?_⟩
    intro a ha b hb
    have lo : a.1 ≤ x.1 := by
      rcases List.mem_append.mp ha with ha | ha
      · exact Nat.le_of_lt ((List.pairwise_append.mp left).2.2 a ha x (by simp))
      · simp at ha
        exact ha ▸ Nat.le_refl _
    have hi : y.1 ≤ b.1 := by
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Nat.le_refl _
      · exact Nat.le_of_lt ((List.pairwise_cons.mp right).1 b hb)
    exact Nat.lt_of_le_of_lt lo (Nat.lt_of_lt_of_le h hi)
end KeyEvidence
