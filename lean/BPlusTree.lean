import Model

namespace PersistCollections.BPlusTree

inductive Page where
  | leaf (rows : List Row)
  | branch (children : List (Nat × Page))

abbrev Child := Nat × Page

/-- All rows visible from one root, in leaf order. Depth includes the root. -/
def flatten : Nat → Page → List Row
  | 0, _ => []
  | _ + 1, .leaf rows => rows
  | depth + 1, .branch children => children.flatMap (fun c => flatten depth c.2)

def orderedRows (rows : List Row) : Prop :=
  rows.Pairwise (fun a b => a.id < b.id)

def separated (depth : Nat) (a b : Child) : Prop :=
  a.1 < b.1 ∧ ∀ row ∈ flatten depth a.2, row.id < b.1

/-- Local fence invariants and enough depth to reach every leaf. -/
def Valid : Nat → Page → Prop
  | 0, _ => False
  | _ + 1, .leaf rows => orderedRows rows
  | depth + 1, .branch children =>
    children ≠ [] ∧ children.Pairwise (separated depth) ∧
      ∀ c ∈ children, Valid depth c.2 ∧ ∀ r ∈ flatten depth c.2, c.1 ≤ r.id

private theorem prefix_filters {α : Type} (xs : List α) (p : α → Bool)
    (ordered : xs.Pairwise (fun a b => p b = true → p a = true)) :
    xs.takeWhile p = xs.filter p ∧ xs.dropWhile p = xs.filter (fun a => !p a) := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons a xs ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp ordered
    cases h : p a with
    | true => simp [List.takeWhile, List.dropWhile, h, (ih tail).1, (ih tail).2]
    | false =>
      have miss : ∀ b ∈ xs, p b = false := by
        intro b member
        cases hb : p b
        · rfl
        · exact False.elim (Bool.false_ne_true (h.symm.trans (head b member hb)))
      have gone : xs.filter p = [] :=
        List.filter_eq_nil_iff.mpr (fun b hb => by simp [miss b hb])
      have keep : xs.filter (fun b => !p b) = xs :=
        List.filter_eq_self.mpr (fun b hb => by simp [miss b hb])
      simp [List.takeWhile, List.dropWhile, h, gone, keep]

private theorem leafScan_eq (rows : List Row) (q : Interval) (h : orderedRows rows) :
    (rows.dropWhile (fun r => decide (r.id < q.first))).takeWhile
      (fun r => decide (r.id ≤ q.last)) = rangeRows rows q := by
  rw [(prefix_filters _ _ (h.imp (by intro a b ab hit; simp at hit ⊢; omega))).2]
  rw [(prefix_filters _ _ ((h.filter _).imp (by intro a b ab hit; simp at hit ⊢; omega))).1]
  simp only [rangeRows, List.filter_filter]
  congr 1
  funext r
  by_cases lo : r.id < q.first
  · simp [Interval.contains, lo, show ¬ q.first ≤ r.id by omega]
  · simp [Interval.contains, lo, Nat.le_of_not_gt lo]

/-- On a partitioned leaf, dropping while is slicing at Rust's partition point. -/
theorem leaf_drop_eq_partition (rows : List Row) (lower : Nat) :
    rows.dropWhile (fun r => decide (r.id < lower)) =
      rows.drop ((rows.takeWhile (fun r => decide (r.id < lower))).length) := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    by_cases h : row.id < lower <;> simp [List.takeWhile, List.dropWhile, h, ih]

/-- Seek to the last fence at or below lower, falling back to the first child. -/
def seek (lower : Nat) : List Child → List Child
  | [] => []
  | [a] => [a]
  | a :: b :: rest => if b.1 ≤ lower then seek lower (b :: rest) else a :: b :: rest

theorem seek_eq_partition (children : List Child) (lower : Nat)
    (sorted : children.Pairwise (fun a b => a.1 < b.1)) :
    seek lower children =
      children.drop ((children.takeWhile (fun c => decide (c.1 ≤ lower))).length - 1) := by
  induction children with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil =>
      by_cases ha : a.1 ≤ lower <;> simp [seek, List.takeWhile, ha]
    | cons b rest =>
      obtain ⟨head, tail⟩ := List.pairwise_cons.mp sorted
      have ab := head b (by simp)
      by_cases hb : b.1 ≤ lower
      · have ha : a.1 ≤ lower := by omega
        simp only [seek, hb, ite_true, ih tail]
        simp [List.takeWhile, ha, hb]
      · by_cases ha : a.1 ≤ lower <;> simp [seek, List.takeWhile, ha, hb]

def window (q : Interval) (children : List Child) : List Child :=
  (seek q.first children).takeWhile (fun c => decide (c.1 ≤ q.last))

def visit (q : Interval) : Nat → Page → List Row
  | 0, _ => []
  | _ + 1, .leaf rows =>
    (rows.dropWhile (fun r => decide (r.id < q.first))).takeWhile
      (fun r => decide (r.id ≤ q.last))
  | depth + 1, .branch children =>
    (window q children).flatMap (fun c => visit q depth c.2)

private theorem range_flatMap (q : Interval) (rows : Child → List Row)
    (children : List Child) :
    rangeRows (children.flatMap rows) q = children.flatMap (fun c => rangeRows (rows c) q) := by
  induction children with
  | nil => rfl
  | cons a rest ih =>
    simpa only [List.flatMap_cons, rangeRows, List.filter_append] using
      congrArg (fun tail => rangeRows (rows a) q ++ tail) ih

private theorem window_keeps_hits (q : Interval) (depth : Nat) (children : List Child)
    (h : children.Pairwise (separated depth))
    (lower : ∀ c ∈ children, ∀ r ∈ flatten depth c.2, c.1 ≤ r.id) :
    (window q children).flatMap (fun c => rangeRows (flatten depth c.2) q) =
      children.flatMap (fun c => rangeRows (flatten depth c.2) q) := by
  have stop (xs : List Child) (sorted : xs.Pairwise (separated depth))
      (bounds : ∀ c ∈ xs, ∀ r ∈ flatten depth c.2, c.1 ≤ r.id) :
      (xs.takeWhile (fun c => decide (c.1 ≤ q.last))).flatMap
          (fun c => rangeRows (flatten depth c.2) q) =
        xs.flatMap (fun c => rangeRows (flatten depth c.2) q) := by
    rw [(prefix_filters _ _ (sorted.imp (by
      intro a b ab hit
      have := ab.1
      simp at hit ⊢
      omega))).1]
    induction xs with
    | nil => rfl
    | cons a rest ih =>
      have tail := ih (List.pairwise_cons.mp sorted).2
        (fun c hc => bounds c (List.mem_cons_of_mem a hc))
      by_cases ha : a.1 ≤ q.last
      · simp [ha, List.flatMap_cons, tail]
      · have gone : rangeRows (flatten depth a.2) q = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro row member
          have bound := bounds a (by simp) row member
          simp [Interval.contains, show ¬ row.id ≤ q.last by omega]
        simp [ha, List.flatMap_cons, gone, tail]
  induction children with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => exact stop _ h lower
    | cons b rest =>
      obtain ⟨head, tail⟩ := List.pairwise_cons.mp h
      unfold window
      simp only [seek]
      split
      next hb =>
        have gone : rangeRows (flatten depth a.2) q = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro row member
          have bound := (head b (by simp)).2 row member
          simp [Interval.contains, show ¬ q.first ≤ row.id by omega]
        rw [List.flatMap_cons, gone, List.nil_append]
        exact ih tail (fun c hc => lower c (List.mem_cons_of_mem a hc))
      next => exact stop _ h lower

/-- The inclusive scan equals filtering every row visible from the pinned root. -/
theorem visit_eq_rangeRows (q : Interval) (depth : Nat) (root : Page)
    (valid : Valid depth root) :
    visit q depth root = rangeRows (flatten depth root) q := by
  induction depth generalizing root with
  | zero => exact False.elim valid
  | succ depth ih =>
    cases root with
    | leaf rows => exact leafScan_eq rows q valid
    | branch children =>
      obtain ⟨_, fences, childValid⟩ := valid
      simp only [visit, flatten, range_flatMap]
      rw [← window_keeps_hits q depth children fences (fun c hc => (childValid c hc).2)]
      have agrees (c : Child) (hc : c ∈ window q children) :
          visit q depth c.2 = rangeRows (flatten depth c.2) q := by
        have kept := (List.takeWhile_prefix (l := seek q.first children)
          (fun c => decide (c.1 ≤ q.last))).sublist.subset hc
        rw [seek_eq_partition children q.first (fences.imp (fun h => h.1))] at kept
        exact ih c.2 (childValid c (List.mem_of_mem_drop kept)).1
      simp only [List.flatMap_def]
      exact congrArg List.flatten (List.map_congr_left agrees)

theorem flatten_ordered (depth : Nat) (root : Page) (valid : Valid depth root) :
    orderedRows (flatten depth root) := by
  induction depth generalizing root with
  | zero => exact False.elim valid
  | succ depth ih =>
    cases root with
    | leaf rows => exact valid
    | branch children =>
      obtain ⟨nonempty, fences, childValid⟩ := valid
      clear nonempty
      simp only [flatten]
      induction children with
      | nil => exact List.Pairwise.nil
      | cons a rest tail =>
        obtain ⟨head, orderedTail⟩ := List.pairwise_cons.mp fences
        have properties c (hc : c ∈ rest) := childValid c (List.mem_cons_of_mem a hc)
        simp only [List.flatMap_cons, orderedRows] at *
        apply List.pairwise_append.mpr
        refine ⟨ih a.2 (childValid a (by simp)).1, tail orderedTail properties, ?_⟩
        intro left hleft right hright
        obtain ⟨b, hb, hrow⟩ := List.mem_flatMap.mp hright
        exact Nat.lt_of_lt_of_le ((head b hb).2 left hleft) ((properties b hb).2 right hrow)

/-- The scan returns the same rows in the same strict ID order as the logical view. -/
theorem visit_same_view (q : Interval) (depth : Nat) (root : Page) (state : State)
    (valid : Valid depth root) (sameView : flatten depth root = state.rows) :
    visit q depth root = rangeRows state.rows q ∧ orderedRows (visit q depth root) := by
  rw [visit_eq_rangeRows q depth root valid]
  exact ⟨congrArg (fun rows => rangeRows rows q) sameView, (flatten_ordered depth root valid).filter _⟩

theorem visit_reversed (q : Interval) (depth : Nat) (root : Page)
    (valid : Valid depth root) (reversed : q.last < q.first) :
    visit q depth root = [] := by
  rw [visit_eq_rangeRows q depth root valid]
  apply List.filter_eq_nil_iff.mpr
  intro row _
  simp only [Interval.contains, decide_eq_true_eq]
  omega

/-- Public entry point: no root or a reversed interval means no page visits. -/
def scan (q : Interval) (depth : Nat) (root : Option Page) : List Row :=
  if q.first ≤ q.last then root.elim [] (visit q depth) else []

theorem scan_eq_rangeRows (q : Interval) (depth : Nat) (root : Option Page)
    (valid : ∀ page, root = some page → Valid depth page) :
    scan q depth root = rangeRows (root.elim [] (flatten depth)) q := by
  cases root with
  | none =>
    by_cases bounds : q.first ≤ q.last <;> simp [scan, bounds, rangeRows]
  | some page =>
    have pageValid := valid page rfl
    by_cases bounds : q.first ≤ q.last
    · simpa [scan, bounds] using visit_eq_rangeRows q depth page pageValid
    · have reversed := visit_reversed q depth page pageValid (Nat.lt_of_not_ge bounds)
      have spec := visit_eq_rangeRows q depth page pageValid
      simpa [scan, bounds] using reversed.symm.trans spec

theorem restrict_visit (depth : Nat) (root : Page) (state : State) (predicate : Predicate)
    (valid : Valid depth root) (sameView : flatten depth root = state.rows)
    (stateValid : state.Valid) :
    restrict (visit predicate.bounds depth root) predicate = restrict state.rows predicate :=
  bplus_restrict state stateValid predicate (fun q => visit q depth root)
    (fun q => (visit_same_view q depth root state valid sameView).1)

-- Each visited subtree consumes only the matches it emitted.
def budgetChunks : Nat → List (List Row) → List Row
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, xs :: rest =>
    xs.take (n + 1) ++ budgetChunks (n + 1 - xs.length) rest

private theorem take_split (xs ys : List Row) (n : Nat) :
    xs.take n ++ ys.take (n - xs.length) = (xs ++ ys).take n := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih => cases n <;> simp [ih]

theorem budgetChunks_eq_take (n : Nat) (chunks : List (List Row)) :
    budgetChunks n chunks = chunks.flatten.take n := by
  induction chunks generalizing n with
  | nil => cases n <;> simp [budgetChunks]
  | cons xs rest ih =>
    cases n with
    | zero => simp [budgetChunks]
    | succ n => simp [budgetChunks, ih, take_split]

def boundedVisit (q : Interval) (depth : Nat) (root : Page) (limit : Nat) : List Row :=
  match depth, root with
  | d + 1, .branch children =>
    budgetChunks limit ((window q children).map (fun c => visit q d c.2))
  | d, page => (visit q d page).take limit

theorem boundedVisit_eq_prefix (q : Interval) (depth : Nat) (root : Page)
    (limit : Nat) (valid : Valid depth root) :
    boundedVisit q depth root limit = (rangeRows (flatten depth root) q).take limit := by
  rw [← visit_eq_rangeRows q depth root valid]
  cases depth <;> cases root <;> simp [boundedVisit, visit, budgetChunks_eq_take, List.flatMap_def]

-- A larger probe on the same pinned root preserves every earlier result.
-- Visit children right to left, consuming each child in descending order.
def descendingVisit (q : Interval) (depth : Nat) (root : Page) (limit : Nat) : List Row :=
  match depth, root with
  | d + 1, .branch children =>
    budgetChunks limit ((window q children).reverse.map (fun c => (visit q d c.2).reverse))
  | d, page => (visit q d page).reverse.take limit

private theorem reversedChunks (xs : List Child) (f : Child → List Row) :
    (xs.reverse.map (fun c => (f c).reverse)).flatten = (xs.flatMap f).reverse := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih, -List.map_reverse]

theorem descendingVisit_eq (q : Interval) (depth : Nat) (root : Page)
    (limit : Nat) (valid : Valid depth root) :
    descendingVisit q depth root limit =
      (rangeRows (flatten depth root) q).reverse.take limit := by
  rw [← visit_eq_rangeRows q depth root valid]
  cases depth <;> cases root <;> simp [descendingVisit, visit, budgetChunks_eq_take, -List.map_reverse] <;> rw [reversedChunks _ (fun c => visit q _ c.2)]

theorem pinned_prefix_consistent (q : Interval) (depth : Nat) (root : Page)
    (small large : Nat) (le : small ≤ large) (valid : Valid depth root) :
    (boundedVisit q depth root large).take small = boundedVisit q depth root small := by
  rw [boundedVisit_eq_prefix q depth root large valid,
      boundedVisit_eq_prefix q depth root small valid, List.take_take, Nat.min_eq_left le]


-- The reader compares the pinned count with the number of projected
-- entries. Key order comes from the valid tree traversal.
def checkedCoverFold {V A : Type} (step : A → V → A) :
    Nat → A → List V → Option A
  | 0, acc, [] => some acc
  | n + 1, acc, v :: vs => checkedCoverFold step n (step acc v) vs
  | _, _, _ => none

theorem checkedCoverFold_eq {V A : Type} (step : A → V → A)
    (n : Nat) (acc : A) (vs : List V) :
    checkedCoverFold step n acc vs =
      if n = vs.length then some (vs.foldl step acc) else none := by
  induction vs generalizing n acc with
  | nil => cases n <;> simp [checkedCoverFold]
  | cons v vs ih => cases n <;> simp [checkedCoverFold, ih]

-- The secondary entries must be the projection of the base rows in
-- index order. The count alone cannot establish this correspondence.
theorem covering_range_fold {V A : Type} (q : Interval) (depth : Nat) (root : Page)
    (valid : Valid depth root) (project : Row → V) (step : A → V → A)
    (initial : A) (n : Nat) (entries : List V)
    (covers : entries = (visit q depth root).map project) :
    checkedCoverFold step n initial entries =
      let rows := rangeRows (flatten depth root) q
      if n = rows.length then some (rows.foldl (fun a r => step a (project r)) initial)
      else none := by
  rw [checkedCoverFold_eq, covers, visit_eq_rangeRows q depth root valid]
  simp [List.foldl_map]

-- Both reads use the same immutable view. None denotes a rejected reference,
-- some none an absent posting. Storage errors propagate outside this model.
section
variable {K V : Type} (read : K → Option V) (decode : V → Option K)
    (verify : K → K → V → Bool) (index : K)

def indexedLookup : Option (Option (K × V)) :=
  match read index with
  | none => some none
  | some pointer => do
    let target ← decode pointer
    let row ← read target
    if verify index target row then some (some (target, row)) else none

theorem indexedLookup_hit (target : K) (row : V) :
    indexedLookup read decode verify index = some (some (target, row)) ↔
      ∃ pointer, read index = some pointer ∧ decode pointer = some target ∧
        read target = some row ∧ verify index target row = true := by
  unfold indexedLookup
  cases h : read index with
  | none => simp
  | some p =>
    cases d : decode p with
    | none => simp [d]
    | some k =>
      cases r : read k with
      | none =>
        by_cases e : k = target
        · subst target; simp [d, r]
        · simp [d, r, e]
      | some v =>
        by_cases e : k = target
        · subst target
          by_cases f : v = row
          · subst row; cases a : verify index k v <;> simp [d, r, a]
          · cases a : verify index k v <;> simp [d, r, a, f]
        · cases a : verify index k v <;> simp [d, r, a, e]

theorem indexedLookup_miss :
    indexedLookup read decode verify index = some none ↔ read index = none := by
  unfold indexedLookup
  cases h : read index with
  | none => simp
  | some p =>
    cases d : decode p with
    | none => simp [d]
    | some k =>
      cases r : read k with
      | none => simp [d, r]
      | some v => cases a : verify index k v <;> simp [d, r, a]
end

end PersistCollections.BPlusTree
