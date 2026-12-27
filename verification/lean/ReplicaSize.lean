import ReplicaRead
namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSize
open Aeneas Aeneas.Std Result
open scoped Classical
noncomputable section

abbrev Item := Option Std.U64
abbrev Slots := Slice Item
abbrev Index := Std.Usize

def scan (all : List Item) : List Item → Item
  | [] => none
  | none::xs => scan all xs
  | some x::xs => if all.length / 2 < all.count (some x) then some x else scan all xs

theorem correct (x : Item) (a : Std.U64) :
    replica.size_agrees x a = ok (decide (x = some a)) := by
  cases x <;> simp [replica.size_agrees]
  split <;> simp_all

open ReplicaVote (inc width)

theorem cursor (s : Slots) (i : Index) (x : Item) (xs : List Item)
    (h : s.val.drop i.val = x::xs) :
    i < s.len ∧ Slice.index_usize s i = ok x ∧ s.val[i.val]? = some x ∧
    s.val.drop (i.val+1) = xs := by
  have get : s.val[i.val]? = some x := by rw [← List.head?_drop,h]; rfl
  have size := congrArg List.length h
  simp only [List.length_drop,List.length_cons] at size
  refine ⟨show i.val < s.val.length by omega,by simp [Slice.index_usize,get],get,?_⟩
  rw [← List.drop_drop,h]; rfl

theorem votes (s : Slots) (a : Std.U64) (xs : List Item) (i n : Index)
    (h : s.val.drop i.val = xs) (hn : n.val ≤ i.val) :
    ∃ k, replica.size_votes_loop s a n i = ok k ∧
      k.val = n.val + xs.count (some a) := by
  induction xs generalizing i n with
  | nil =>
    have sz := congrArg List.length h
    simp only [List.length_drop,List.length_nil] at sz
    have last : ¬i < s.len := not_lt.mpr (show s.val.length ≤ i.val by omega)
    unfold replica.size_votes_loop
    rw [loop]
    simp only [replica.size_votes_loop.body,last,ite_false,bind_ok]
    exact ⟨n,rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨lt,get,_,tail⟩ := cursor s i x xs h
    have small : i.val+1 < 2^UScalarTy.Usize.numBits :=
      lt_of_le_of_lt (show i.val+1 ≤ s.len.val from lt) s.len.hBounds
    obtain ⟨j,add,v⟩ := inc i small
    rw [← v] at tail
    unfold replica.size_votes_loop
    rw [loop]
    by_cases eq : x = some a
    · obtain ⟨m,plus,w⟩ := inc n (by omega)
      obtain ⟨k,run,num⟩ := ih j m tail (by omega)
      have step : replica.size_votes_loop.body s a n i = ok (ControlFlow.cont (m,j)) := by
        simp only [replica.size_votes_loop.body,lt,ite_true,get,bind_ok,correct,eq,decide_true,plus,add]
      refine ⟨k,?_,?_⟩
      · simp only [step,bind_ok];exact run
      · simp [eq]; omega
    · obtain ⟨k,run,num⟩ := ih j n tail (by omega)
      have step : replica.size_votes_loop.body s a n i = ok (ControlFlow.cont (n,j)) := by
        simp only [replica.size_votes_loop.body,lt,ite_true,get,bind_ok,correct,eq,decide_false,Bool.false_eq_true,ite_false,add]
      refine ⟨k,?_,?_⟩
      · simp only [step,bind_ok];exact run
      · simp [eq]; omega


theorem search (s : Slots) (w : Index) (hw : w.val = s.val.length)
    (xs : List Item) (i : Index) (h : s.val.drop i.val = xs) :
    ∃ out, replica.majority_size_loop s w i = ok out ∧
      out = scan s.val xs := by
  induction xs generalizing i with
  | nil =>
    have sz := congrArg List.length h
    simp only [List.length_drop,List.length_nil] at sz
    have done : ¬i < w := not_lt.mpr (show w.val ≤ i.val by omega)
    unfold replica.majority_size_loop
    rw [loop]
    simp only [replica.majority_size_loop.body,done,ite_false,bind_ok]
    exact ⟨none,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨lt,get,_,tail⟩ := cursor s i x xs h
    have lt' : i < w := show i.val < w.val from hw.symm ▸ (show i.val < s.val.length from lt)
    obtain ⟨j,add,v⟩ := inc i (lt_of_le_of_lt (show i.val+1 ≤ s.len.val from lt) s.len.hBounds)
    rw [← v] at tail
    obtain ⟨out,run,res⟩ := ih j tail
    unfold replica.majority_size_loop
    rw [loop]
    cases x with
    | none =>
      have step : replica.majority_size_loop.body s w i = ok (ControlFlow.cont j) := by
        simp only [replica.majority_size_loop.body,lt',ite_true,get,bind_ok,add]
      refine ⟨out,?_,res⟩
      simp only [step,bind_ok];exact run
    | some x =>
      obtain ⟨k,vote,num⟩ := votes s x s.val 0#usize 0#usize rfl le_rfl
      change k.val = 0 + _ at num
      have half : ∃ d : Index, w / 2#usize = ok d ∧ d.val=w.val/2 := by
        change ∃ d, UScalar.div w 2#usize = ok d ∧ _
        rw [UScalar.div,ite_eq_left_iff.mpr (fun h => False.elim (h (by decide)))]
        exact ⟨_,rfl,rfl⟩
      obtain ⟨d,div,dv⟩ := half
      change replica.size_votes _ _ = _ at vote
      by_cases win : k > d
      · have step : replica.majority_size_loop.body s w i = ok (ControlFlow.done (some x)) := by
          simp only [replica.majority_size_loop.body,lt',ite_true,get,bind_ok,vote,div,win]
        have high : s.val.length / 2 < s.val.count (some x) := by
          have : d.val < k.val := win
          omega
        refine ⟨some x,?_,?_⟩
        · simp only [step,bind_ok]
        · simp only [scan,high,ite_true]
      · have step : replica.majority_size_loop.body s w i = ok (ControlFlow.cont j) := by
          simp only [replica.majority_size_loop.body,lt',ite_true,get,bind_ok,vote,div,win,ite_false,add]
        have low : ¬s.val.length / 2 < s.val.count (some x) := by
          have : k.val ≤ d.val := le_of_not_gt win
          omega
        refine ⟨out,?_,?_⟩
        · simp only [step,bind_ok];exact run
        · simp only [scan,low,ite_false];exact res


theorem selection (s : Slots) (five : Bool) :
    ∃ out, replica.majority_size s five = ok out ∧
      out = (if s.val.length=(width five).val then scan s.val s.val else none) := by
  have init : (if five then ok 5#usize else ok 3#usize) = ok (width five) := by cases five <;> rfl
  simp only [replica.majority_size,init,bind_ok,bne_iff_ne]
  by_cases he : s.len=width five
  · have w : (width five).val = s.val.length := by rw [← he];rfl
    simp only [he,ne_eq,not_true_eq_false,ite_false,w,ite_true]
    exact search s _ w s.val 0#usize rfl
  · have ne : s.val.length≠(width five).val := fun h => he (UScalar.eq_of_val_eq h)
    rw [ite_eq_left he,ite_eq_right ne]
    exact ⟨none,rfl,rfl⟩

theorem disjoint (s : List Item) {x y : Std.U64} (ne : x ≠ y) :
    s.count (some x) + s.count (some y) ≤ s.length := by
  induction s with
  | nil => simp
  | cons z zs ih =>
    by_cases hx : z = some x
    · subst z; simp [ne]; omega
    by_cases hy : z = some y
    · subst z; simp [Ne.symm ne]; omega
    simp [hx,hy]; omega

theorem sound (s xs : List Item) (x : Std.U64) (run : scan s xs = some x) :
    s.length / 2 < s.count (some x) := by
  induction xs with
  | nil => simp [scan] at run
  | cons a xs ih =>
    cases a with
    | none => exact ih run
    | some y =>
      rw [scan] at run
      split at run
      next win => rwa [← Option.some.inj run]
      · exact ih run

theorem complete (s xs : List Item) (x : Std.U64)
    (high : s.length / 2 < s.count (some x)) (mem : some x ∈ xs) :
    scan s xs = some x := by
  induction xs with
  | nil => simp at mem
  | cons a xs ih =>
    cases a with
    | none => exact ih (by simpa using mem)
    | some y =>
      by_cases eq : x = y
      · subst y; simp [scan,high]
      have bound := disjoint s eq
      have low : ¬ s.length / 2 < s.count (some y) := by omega
      rw [scan,ite_eq_right low]
      exact ih (by simpa [eq] using mem)

theorem sizeIff (s : Slots) (five : Bool) (x : Std.U64) :
    replica.majority_size s five = ok (some x) ↔
    s.val.length = (width five).val ∧ (width five).val / 2 < s.val.count (some x) := by
  obtain ⟨out,run,rfl⟩ := selection s five
  rw [run,Result.ok.injEq]
  split
  next size =>
    rw [← size]
    exact ⟨fun h => ⟨rfl,sound _ _ _ h⟩,fun h =>
      complete _ _ _ h.2 (List.count_pos_iff.mp (Nat.zero_lt_of_lt h.2))⟩
  next bad => simp [bad]

theorem refused (s : Slots) (five : Bool) :
    replica.majority_size s five = ok none ↔
      s.val.length ≠ (width five).val ∨
      ∀ x : Std.U64, s.val.count (some x) ≤ (width five).val / 2 := by
  constructor
  · intro miss
    by_cases size : s.val.length = (width five).val
    · refine Or.inr (fun x => le_of_not_gt fun high => ?_)
      have run := (sizeIff s five x).mpr ⟨size,high⟩
      simp [miss] at run
    · exact Or.inl size
  · intro bad
    obtain ⟨out,run,_⟩ := selection s five
    cases out with
    | none => exact run
    | some x =>
      obtain ⟨size,high⟩ := (sizeIff s five x).mp run
      exact (bad.elim (fun ne => ne size) (fun low => (not_lt_of_ge (low x)) high)).elim

/-- Potential read results paired with metadata in directory slot order.
    None covers missing entries and I/O failures. -/
abbrev Row := Item × ReplicaVote.Item

def gated (n : Std.U64) (row : Row) : ReplicaVote.Item :=
  if row.1 = some n then row.2 else none

theorem countBound (rows : List Row) (n : Std.U64) (p : ReplicaVote.Payload) :
    ((rows.map (gated n)).map ReplicaVote.value).count (some p) ≤
      (rows.map Prod.fst).count (some n) := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    simp only [List.map_cons,List.count_cons,beq_iff_eq]
    by_cases eq : row.1 = some n
    · rw [ite_eq_left eq]
      split <;> omega
    · simp [gated,eq,ReplicaVote.value] at *
      exact ih

/-- Both votes use the configured denominator. Only slots that reported
    this size may supply payload votes. -/
theorem twoStage (sizes : Slots) (bytes : ReplicaVote.Slots) (rows : List Row)
    (five : Bool) (n : Std.U64) (expected : Index) (p : ReplicaVote.Payload)
    (metadata : sizes.val = rows.map Prod.fst) (io : bytes.val = rows.map (gated n))
    (configured : rows.length = (width five).val)
    (size : n.val = expected.val) (length : p.length = expected.val)
    (copies : (width five).val / 2 <
      ((rows.map (gated n)).map ReplicaVote.value).count (some p)) :
    replica.majority_size sizes five = ok (some n) ∧
    n.val = p.length ∧
    ∃ idx, replica.majority (ReplicaStorage.exactSlots expected bytes) five = ok idx ∧
      ReplicaVote.lookup (ReplicaStorage.exactSlots expected bytes) idx = some p := by
  refine ⟨(sizeIff _ _ _).mpr ?_,size.trans length.symm,?_⟩
  · rw [metadata,List.length_map]
    exact ⟨configured,copies.trans_le (countBound rows n p)⟩
  · refine ReplicaStorage.exactWinner expected bytes five p ?_ length ?_
    · rw [io,List.length_map]; exact configured
    · rw [io]; exact copies


open Adaptive.TypedGraph

private theorem payloadSound (all rest : Replication.Slots) (p : ReplicaVote.Payload)
    (run : Replication.scan all rest = some p) :
    all.length / 2 < all.count (some p) := by
  induction rest with
  | nil => simp [Replication.scan] at run
  | cons x xs ih =>
    cases x with
    | none => exact ih run
    | some y =>
      rw [Replication.scan] at run
      split at run
      next win => rwa [← Option.some.inj run]
      · exact ih run

/-- A size majority alone is insufficient. A selected payload must itself
    occur in a strict majority of the original configured positions. -/
theorem payloadRequired (bytes : ReplicaVote.Slots) (five : Bool) (expected : Index)
    (p : ReplicaVote.Payload) (idx : Option Index)
    (run : replica.majority (ReplicaStorage.exactSlots expected bytes) five = ok idx)
    (found : ReplicaVote.lookup (ReplicaStorage.exactSlots expected bytes) idx = some p) :
    bytes.val.length = (width five).val ∧ p.length = expected.val ∧
    (width five).val / 2 < (bytes.val.map ReplicaVote.value).count (some p) := by
  obtain ⟨j,eq,vote⟩ := ReplicaVote.exactSelect (ReplicaStorage.exactSlots expected bytes) five
  have same := Result.ok_injective (eq.symm.trans run)
  subst j
  rw [found,Replication.select] at vote
  split at vote
  next size =>
    have high := payloadSound _ _ _ vote.symm
    rw [size,ReplicaStorage.slotsVal,ReplicaStorage.exactCount] at high
    simp only [ReplicaStorage.slotsVal,List.length_map] at size
    split at high
    next length => exact ⟨size,length,high⟩
    · omega
  · contradiction

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSize
