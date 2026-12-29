import Origins

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Routing
open Aeneas Aeneas.Std Result
open PersistCollections PersistCollections.BPlusTree PersistCollections.BPlusTree.Cow
open PersistCollections.BPlusTree.Cow.Physical
abbrev Index := Std.Usize

theorem minus (a b : Index) (le : b.val ≤ a.val) :
    ∃ n : Index, a - b = ok n ∧ n.val = a.val - b.val := by
  have eq : a - b = UScalar.sub a b := rfl
  rw [eq,UScalar.sub]
  split
  · omega
  · refine ⟨_,rfl,?_⟩
    have bound := a.bv.isLt
    simp only [UScalar.val,BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)

theorem plus (a b limit : Index) (le : a.val + b.val ≤ limit.val) :
    ∃ n : Index, a + b = ok n ∧ n.val = a.val + b.val := by
  have eq : a + b = UScalar.add a b := rfl
  rw [eq,UScalar.add,UScalar.tryMk,UScalar.tryMkOpt]
  split
  · refine ⟨_,rfl,?_⟩
    simp
  next h =>
    simp [UScalar.check_bounds] at h
    scalar_tac

theorem half (a : Index) : ∃ n : Index, a / 2#usize = ok n ∧ n.val = a.val / 2 := by
  have eq : a / 2#usize = UScalar.div a 2#usize := rfl
  rw [eq,UScalar.div,ite_eq_left_iff.mpr (fun h => False.elim (h (by decide)))]
  exact ⟨_,rfl,rfl⟩

variable {F : Type} {ops : Fences F} {arg : F} {n : Index} {slot : Nat}

def Probe (ops : Fences F) (arg : F) (n : Index) (slot : Nat) :=
  ∀ i : Index, 0 < i.val → i.val < n.val →
    ops.at_or_before arg i = ok (decide (i.val ≤ slot))

theorem search (probe : Probe ops arg n slot) (lo hi : Index)
    (left : lo.val ≤ slot) (right : slot < hi.val) (bound : hi.val ≤ n.val) :
    ∃ out : Index, child_index_loop ops arg lo hi = ok out ∧ out.val = slot := by
  induction width : hi.val - lo.val using Nat.strong_induction_on generalizing lo hi with
  | ind width ih =>
    obtain ⟨gap,sub,len⟩ := minus hi lo (by omega)
    unfold child_index_loop
    rw [loop]
    simp only [child_index_loop.body,sub,bind_ok]
    split
    next big =>
      change 1 < gap.val at big
      obtain ⟨d,div,dh⟩ := half gap
      obtain ⟨mid,add,mh⟩ := plus lo d hi (by omega)
      have low : lo.val < mid.val := by omega
      have high : mid.val < hi.val := by omega
      rw [div,bind_ok,add,bind_ok,probe mid (by omega) (by omega),bind_ok]
      by_cases lower : mid.val ≤ slot
      · simp only [lower,decide_true,↓reduceIte,bind_ok]
        exact ih (hi.val - mid.val) (by omega) mid hi lower right bound rfl
      · simp only [lower,decide_false,Bool.false_eq_true,↓reduceIte,bind_ok]
        exact ih (mid.val - lo.val) (by omega) lo mid left (by omega) (by omega) rfl
    next small =>
      change ¬ 1 < gap.val at small
      exact ⟨lo,by simp only [bind_ok],by omega⟩

def cut (key : Nat) (cs : List Link) :=
  (cs.takeWhile (fun c => decide (c.1 ≤ key))).length

def index (key : Nat) (cs : List Link) := cut key cs - 1

theorem cut_spec (key : Nat) (cs : List Link)
    (sorted : cs.Pairwise (fun a b => a.1 < b.1)) (i : Nat) (hi : i < cs.length) :
    cs[i].1 ≤ key ↔ i < cut key cs := by
  induction cs generalizing i with
  | nil => contradiction
  | cons a cs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp sorted
    by_cases h : a.1 ≤ key
    · cases i with
      | zero => simp [cut,List.takeWhile,h]
      | succ i =>
        have step := ih tail i (by simpa using hi)
        simpa [cut,List.takeWhile,h] using step
    · cases i with
      | zero => simp [cut,List.takeWhile,h]
      | succ i =>
        have inside : i < cs.length := by simpa using hi
        have gt := first cs[i] (List.getElem_mem inside)
        have miss : ¬ cs[i].1 ≤ key := by omega
        simp [cut,List.takeWhile,h,miss]

theorem index_lt (key : Nat) {cs : List Link} (nonempty : cs ≠ []) :
    index key cs < cs.length := by
  have h : cut key cs ≤ cs.length := by
    have parts := congrArg List.length (show cs.takeWhile (fun c => decide (c.1 ≤ key)) ++ cs.dropWhile (fun c => decide (c.1 ≤ key)) = cs from List.takeWhile_append_dropWhile)
    rw [List.length_append] at parts
    unfold cut; omega
  have pos := List.length_pos_iff.mpr nonempty
  unfold index
  omega

/-- Only the comparison at a valid Vec slot is an adapter contract. -/
structure Input (ops : Fences F) (arg : F) (n : Index) (key : Nat) (cs : List Link) : Prop where
  size : n.val = cs.length
  nonempty : cs ≠ []
  sorted : cs.Pairwise (fun a b => a.1 < b.1)
  compare : ∀ (i : Index) (h : i.val < cs.length),
    ops.at_or_before arg i = ok (decide (cs[i.val].1 ≤ key))

theorem child_index_exact (input : Input ops arg n key cs) :
    ∃ out : Index, child_index ops arg n = ok out ∧ out.val = index key cs := by
  have lt := index_lt key input.nonempty
  have len := input.size
  apply search (slot := index key cs) _ 0#usize n (Nat.zero_le _) (by omega) le_rfl
  intro i pos hi
  rw [input.compare i (by omega)]
  have eq := cut_spec key cs input.sorted i.val (by omega)
  unfold index
  simp only [eq]
  congr 1
  exact decide_eq_decide.mpr (by omega)

def Correct (key : Nat) (cs : List Link) (j : Nat) : Prop :=
  ∃ h : j < cs.length, (j = 0 ∨ cs[j].1 ≤ key) ∧
    ∀ k, j < k → ∀ hk : k < cs.length, key < cs[k].1

theorem unique_slot (key : Nat) (cs : List Link)
    (sorted : cs.Pairwise (fun a b => a.1 < b.1)) (j : Nat) :
    Correct key cs j ↔ j < cs.length ∧ j = index key cs := by
  unfold Correct index
  constructor
  · rintro ⟨h,lo,hi⟩
    refine ⟨h,?_⟩
    rw [cut_spec key cs sorted j h] at lo
    have last : cut key cs ≤ j+1 := by
      by_cases next : j+1 < cs.length
      · have a := hi (j+1) (by omega) next
        have b := cut_spec key cs sorted (j+1) next
        omega
      · have bound := index_lt key (cs := cs) (by intro e; simp [e] at h)
        unfold index at bound
        omega
    omega
  · rintro ⟨h,eq⟩
    refine ⟨h,?_,?_⟩
    · rw [cut_spec key cs sorted j h]; omega
    · intro k gt hk
      have b := cut_spec key cs sorted k hk
      omega

/-- The Rust adapter returns children[slot] and keeps slot for rebuild. -/
def Selected (key : Nat) (cs : List Link) (child : Link) (j : Nat) :=
  ∃ (F : Type) (ops : Fences F) (arg : F) (n out : Index),
    Input ops arg n key cs ∧ child_index ops arg n = ok out ∧
    j = out.val ∧ cs[j]? = some child

theorem Selected.correct (sel : Selected key cs child j) :
    Correct key cs j ∧ j = index key cs ∧
    cs = cs.take j ++ child :: cs.drop (j+1) := by
  obtain ⟨_,_,_,_,_,input,run,rfl,atSlot⟩ := sel
  obtain ⟨_,eq,value⟩ := child_index_exact input
  rw [run] at eq
  cases Result.ok_injective eq
  refine ⟨(unique_slot key cs input.sorted _).mpr
    ⟨value.symm ▸ index_lt key input.nonempty,value⟩,value,?_⟩
  obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp atSlot
  rw [← e]
  exact (List.take_append_drop _ cs).symm.trans (by rw [List.drop_eq_getElem_cons lt])

/-- The selected slot is the unique possible owner of an existing key,
    assuming the branch's fence intervals contain its children's keys. -/
theorem Selected.owner (sel : Selected key cs child j)
    (contains : Link → Nat → Prop)
    (lower : ∀ i (h : i < cs.length), contains cs[i] key → cs[i].1 ≤ key)
    (upper : ∀ i (h : i < cs.length), contains cs[i] key →
      ∀ k, i < k → ∀ hk : k < cs.length, key < cs[k].1)
    (found : ∃ i, ∃ h : i < cs.length, contains cs[i] key) :
    contains child key := by
  obtain ⟨i,hi,hit⟩ := found
  have eq := sel.correct.2.1
  obtain ⟨_,_,_,_,_,input,_,_,atSlot⟩ := sel
  have correct : Correct key cs i := ⟨hi,.inr (lower i hi hit),upper i hi hit⟩
  have same := ((unique_slot key cs input.sorted i).mp correct).2.trans eq.symm
  rw [← same] at atSlot
  rw [List.getElem?_eq_getElem hi] at atSlot
  cases atSlot
  exact hit

theorem cut_map (cs : List Link) (children : List Child)
    (keys : cs.map Prod.fst = children.map Prod.fst) (key : Nat) :
    cut key cs = (children.takeWhile (fun c => decide (c.1 ≤ key))).length := by
  induction cs generalizing children with
  | nil => simp at keys; subst children; rfl
  | cons a cs ih =>
    cases children with
    | nil => simp at keys
    | cons b bs =>
      simp at keys
      have tail := ih bs keys.2
      unfold cut at *
      simp [List.takeWhile,keys.1]
      split <;> simp [tail]

theorem Selected.logical (sel : Selected key cs child j)
    (children : List Child) (keys : cs.map Prod.fst = children.map Prod.fst)
    (ordered : children.Pairwise (fun a b => a.1 < b.1))
    (update : Child → Option (List Child)) :
    editChildren key update children =
      match children.drop j with
      | [] => none
      | c :: rest => (update c).map (fun out => children.take j ++ out ++ rest) := by
  rw [editChildren_eq_partition key update children ordered,sel.correct.2.1,index,cut_map cs children keys]
  rfl

/-- Transfer the result to the actual rows of a well-formed logical
    forest. Every occurrence of this key must be at the selected slot. -/
theorem Selected.existing {row : Row} {children : List Child} (sel : Selected row.id cs child j)
    (keys : cs.map Prod.fst = children.map Prod.fst)
    (forest : Forest depth children) (i : Nat) (hi : i < children.length)
    (hit : row ∈ flatten depth children[i].2) : i = j := by
  have n : cs.length = children.length := by
    simpa using congrArg List.length keys
  have fence (k : Nat) (hk : k < cs.length) (hc : k < children.length) :
      cs[k].1 = children[k].1 := by
    have eq := congrArg (fun xs : List Nat => xs[k]?) keys
    simpa [List.getElem?_eq_getElem hk,List.getElem?_eq_getElem hc] using eq
  have correct : Correct row.id cs i := by
    refine ⟨by omega,.inr ?_,?_⟩
    · rw [fence i _ hi]
      exact fence_le (forest.2 _ (List.getElem_mem hi)) hit
    · intro k gt hk
      have hc : k < children.length := by omega
      rw [fence k hk hc]
      exact (List.pairwise_iff_getElem.mp (forest_fences forest) i k hi hc gt).2 row hit
  have eq := sel.correct.2.1
  obtain ⟨_,_,_,_,_,input,_⟩ := sel
  exact ((unique_slot row.id cs input.sorted i).mp correct).2.trans eq.symm

-- The full branch fast path makes four bounded comparisons.
def advanceSlot (key : Nat) (cs : List Link) (base step : Nat) : Nat :=
  if h : base + step < cs.length then
    if cs[base + step].1 ≤ key then base + step else base
  else base

theorem halfSlot (key : Nat) (cs : List Link)
    (sorted : cs.Pairwise (fun a b => a.1 < b.1))
    (base step : Nat) (positive : 0 < step)
    (room : base + step + step ≤ cs.length)
    (lo : base ≤ index key cs) (hi : index key cs < base + step + step) :
    let next := advanceSlot key cs base step
    next ≤ index key cs ∧ index key cs < next + step ∧ next + step ≤ cs.length := by
  have h : base + step < cs.length := by omega
  simp only [advanceSlot, dite_eq_left h, cut_spec key cs sorted _ h]
  unfold index at *
  split <;> omega

theorem fullRoute (key : Nat) (cs : List Link)
    (sorted : cs.Pairwise (fun a b => a.1 < b.1)) (size : cs.length = 16) :
    [8,4,2,1].foldl (advanceSlot key cs) 0 = index key cs := by
  have lt := index_lt key (cs := cs) (by intro e; simp [e] at size)
  have a := halfSlot key cs sorted 0 8 (by decide) (by omega) (by omega) (by omega)
  have b := halfSlot key cs sorted _ 4 (by decide) a.2.2 a.1 a.2.1
  have c := halfSlot key cs sorted _ 2 (by decide) b.2.2 b.1 b.2.1
  have d := halfSlot key cs sorted _ 1 (by decide) c.2.2 c.1 c.2.1
  simp only [List.foldl_cons, List.foldl_nil]
  exact Nat.le_antisymm d.1 (Nat.le_of_lt_succ d.2.1)

-- Interpret the second component as a payload identifier. An exact
-- equality check is necessary because routing alone returns a predecessor.
theorem fullLeaf (key : Nat) (rows : List Link)
    (sorted : rows.Pairwise (fun a b => a.1 < b.1)) (size : rows.length = 16)
    (value : Address) :
    rows[[8,4,2,1].foldl (advanceSlot key rows) 0]? = some (key, value) ↔
      (key, value) ∈ rows := by
  rw [fullRoute key rows sorted size]
  constructor
  · exact List.mem_of_getElem?
  · intro mem
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp mem
    have found : Correct key rows i := by
      refine ⟨hi, Or.inr ?_, ?_⟩
      · simp [eq]
      · intro j gt hj
        have lt := List.pairwise_iff_getElem.mp sorted i j hi hj gt
        simpa [eq] using lt
    rw [← ((unique_slot key rows sorted i).mp found).2, List.getElem?_eq_getElem hi, eq]

-- Each decoded branch starts with its incoming fence. A selected
-- child in that sorted branch cannot lower the fence.
inductive MemoPath : Nat → Nat → Prop where
  | leaf (k : Nat) : MemoPath k k
  | step {first child : Link} {rest : List Link} {query j last : Nat}
      (sel : Selected query (first :: rest) child j)
      (tail : MemoPath child.1 last) : MemoPath first.1 last

theorem MemoPath.lower {root leaf : Nat} (path : MemoPath root leaf) :
    root ≤ leaf := by
  induction path with
  | leaf => exact Nat.le_refl _
  | step sel _ ih =>
    obtain ⟨_,_,_,_,_,input,_,_,atSlot⟩ := sel
    have ordered := (List.pairwise_cons.mp input.sorted).1
    apply Nat.le_trans _ ih
    rcases List.mem_cons.mp (List.mem_of_getElem? atSlot) with eq | mem
    · rw [eq]
    · exact Nat.le_of_lt (ordered _ mem)

theorem memoGuard {root leaf : Nat} (path : MemoPath root leaf)
    (key : Nat) (upperOK : Prop) :
    (root ≤ key ∧ leaf ≤ key ∧ upperOK) ↔ (leaf ≤ key ∧ upperOK) :=
  ⟨And.right, fun h => ⟨Nat.le_trans path.lower h.1, h⟩⟩

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Routing
