import Ranking

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Planner.Sorting
open Aeneas Aeneas.Std Result Histogram Rank
variable {α : Type}

structure Cursor (α : Type) where
  left : List α
  right : List α
  output : List α

/-- Vec::split_off, the remaining slices of the two IntoIters, and the output Vec. -/
def seq (le : α → α → Bool) : sorting.Sequence (List α) (Cursor α) where
  split xs i := ok (xs.take i.val,xs.drop i.val)
  begin l r := ok ⟨l,r,[]⟩
  compare_heads s := match s.left,s.right with
    | x::_,y::_ => ok (some (le x y))
    | _,_ => ok none
  move_left s := match s.left with
    | [] => fail .panic
    | x::xs => ok ⟨xs,s.right,s.output ++ [x]⟩
  move_right s := match s.right with
    | [] => fail .panic
    | y::ys => ok ⟨s.left,ys,s.output ++ [y]⟩
  finish s := ok (s.output ++ s.left ++ s.right)

theorem drain (le : α → α → Bool) (l r acc : List α) :
    ∃ s, sorting.merge_loop (seq le) ⟨l,r,acc⟩ = ok s ∧
      (seq le).finish s = ok (acc ++ List.merge l r le) := by
  induction size : l.length + r.length using Nat.strong_induction_on generalizing l r acc with
  | ind size ih =>
    unfold sorting.merge_loop
    rw [loop]
    cases l with
    | nil => exact ⟨⟨[],r,acc⟩,by simp [sorting.merge_loop.body,seq]⟩
    | cons x xs =>
      cases r with
      | nil => exact ⟨⟨x::xs,[],acc⟩,by simp [sorting.merge_loop.body,seq]⟩
      | cons y ys =>
        simp only [List.length_cons] at size
        cases h : le x y with
        | true =>
          have step : sorting.merge_loop.body (seq le) ⟨x::xs,y::ys,acc⟩ =
              ok (ControlFlow.cont ⟨xs,y::ys,acc ++ [x]⟩) := by simp [sorting.merge_loop.body,seq,h]
          obtain ⟨s,rec,done⟩ := ih (xs.length + (y::ys).length) (by simp; omega)
            xs (y::ys) (acc ++ [x]) rfl
          rw [step,bind_ok]
          exact ⟨s,rec,by rw [List.merge]; simpa [h] using done⟩
        | false =>
          have step : sorting.merge_loop.body (seq le) ⟨x::xs,y::ys,acc⟩ =
              ok (ControlFlow.cont ⟨x::xs,ys,acc ++ [y]⟩) := by simp [sorting.merge_loop.body,seq,h]
          obtain ⟨s,rec,done⟩ := ih ((x::xs).length + ys.length) (by simp; omega)
            (x::xs) ys (acc ++ [y]) rfl
          rw [step,bind_ok]
          exact ⟨s,rec,by rw [List.merge]; simpa [h] using done⟩

theorem merge (le : α → α → Bool) (l r : List α) :
    sorting.merge (seq le) l r = ok (List.merge l r le) := by
  obtain ⟨s,run,done⟩ := drain le l r []
  rw [sorting.merge,show (seq le).begin l r = ok ⟨l,r,[]⟩ from rfl,bind_ok,run,bind_ok]
  exact done

theorem extracted (le : α → α → Bool) (xs : List α) (n : Std.Usize)
    (size : n.val = xs.length) :
    sorting.sort (seq le) xs n = ok (xs.mergeSort le) := by
  induction len : xs.length using Nat.strong_induction_on generalizing xs n with
  | ind len ih =>
    rw [sorting.sort]
    split
    next small =>
      change n.val < 2 at small
      cases xs with
      | nil => simp
      | cons x xs =>
        have e : xs = [] := List.length_eq_zero_iff.mp (by simp at size; omega)
        simp [e]
    next big =>
      change ¬ n.val < 2 at big
      obtain ⟨r,div,rv⟩ := Routing.half n
      obtain ⟨l,sub,lv⟩ := Routing.minus n r (by omega)
      have ll : l.val = (xs.take l.val).length := by rw [List.length_take]; omega
      have rr : r.val = (xs.drop l.val).length := by rw [List.length_drop]; omega
      have cut : (seq le).split xs l = ok (xs.take l.val,xs.drop l.val) := rfl
      have left := ih (xs.take l.val).length (by omega) _ l ll rfl
      have right := ih (xs.drop l.val).length (by omega) _ r rr rfl
      simp only [div,sub,cut,uncurry,bind_ok,left,right,merge]
      rw [← List.mergeSort_append _ _ (by omega) (by omega),List.take_append_drop]


/-- The Rust adapter tests compare(a,b) != Greater. No order laws are
    required for termination or preservation of the input multiset. -/
theorem permutation (le : α → α → Bool) (xs : List α) (n : Std.Usize)
    (size : n.val = xs.length) :
    ∃ ys, sorting.sort (seq le) xs n = ok ys ∧ ys.Perm xs :=
  ⟨_,extracted le xs n size,List.mergeSort_perm _ _⟩

theorem multiplicity [BEq α] (le : α → α → Bool) (xs : List α) (n : Std.Usize)
    (size : n.val = xs.length) (x : α) :
    (do let ys ← sorting.sort (seq le) xs n
        ok (ys.count x)) = ok (xs.count x) := by
  obtain ⟨ys,h,p⟩ := permutation le xs n size
  rw [h,bind_ok,p.count_eq]

theorem stable (le : α → α → Bool)
    (trans : ∀ a b c, le a b → le b c → le a c)
    (total : ∀ a b, le a b || le b a)
    (xs : List α) (n : Std.Usize) (size : n.val = xs.length) :
    ∃ ys, sorting.sort (seq le) xs n = ok ys ∧ ys.Perm xs ∧
      ys.Pairwise (fun a b => le a b = true) ∧
      ∀ same : α → Bool, (∀ a b, same a → same b → le a b) →
        ys.filter same = xs.filter same := by
  refine ⟨_,extracted le xs n size,List.mergeSort_perm _ _,
    List.pairwise_mergeSort trans total _,?_⟩
  intro same tied
  have ord : (xs.filter same).Pairwise (fun a b => le a b = true) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj _
    exact tied _ _ (List.mem_filter.mp (List.getElem_mem hi)).2
      (List.mem_filter.mp (List.getElem_mem hj)).2
  have sub := (List.sublist_mergeSort trans total ord (List.filter_sublist)).filter same
  have s : (xs.filter same).Sublist ((xs.mergeSort le).filter same) := by simpa using sub
  exact (s.eq_of_length ((List.mergeSort_perm xs le).filter same).length_eq.symm).symm

def byRel (r : α → α → Prop) [DecidableRel r] (x y : α) := decide (r x y)

theorem ordered (r : α → α → Prop) [DecidableRel r] [_root_.Std.Total r] [IsTrans α r]
    (xs : List α) (n : Std.Usize) (size : n.val = xs.length) :
    ∃ ys, sorting.sort (seq (byRel r)) xs n = ok ys ∧ ys.Perm xs ∧ ys.Pairwise r :=
  ⟨_,extracted _ xs n size,List.mergeSort_perm _ _,List.pairwise_mergeSort' _ _⟩

section Frequency
variable [LinearOrder α]

/-- The ranking comparator breaks ties by key, so the ranked permutation
    is unique, even if the input contains duplicate key-score pairs. -/
local instance : _root_.Std.Antisymm (ahead (α := α)) where
  antisymm a b ab ba := by
    rcases ab with h|⟨e,u⟩ <;> rcases ba with g|⟨f,v⟩
    · omega
    · rw [f] at h; omega
    · rw [e] at g; omega
    · exact Prod.ext (le_antisymm u v) e

theorem top_prefix (items : List (Item α)) (n k : Std.Usize) (size : n.val = items.length) :
    ∃ ys, sorting.sort (seq (byRel ahead)) items n = ok ys ∧
      select k items.reverse = ok (ys.take k.val) := by
  obtain ⟨ys,h,perm,ord⟩ := ordered ahead items n size
  obtain ⟨zs,p,o,sel,_⟩ := top_k k items
  have eq := (p.trans perm.symm).eq_of_pairwise' o ord
  exact ⟨ys,h,eq ▸ sel⟩

def asc : α → α → Bool := byRel (· ≤ ·)

theorem sort_counts (xs : List α) (n : Std.Usize) (size : n.val = xs.length) :
    ∃ ys items, sorting.sort (seq asc) xs n = ok ys ∧
      ranking.frequencies groups ⟨ys,none,[]⟩ = ok ⟨[],none,items⟩ ∧
      Exact ys items ∧ ∀ p ∈ items, xs.count p.1 = p.2.val := by
  obtain ⟨ys,h,perm,ord⟩ := ordered (· ≤ ·) xs n size
  have fit : xs.length ≤ limit := by
    have hn := n.hBounds
    change n.val < 2^System.Platform.numBits at hn
    unfold limit
    rcases System.Platform.numBits_eq with e|e <;> rw [e] at hn <;> omega
  obtain ⟨items,run,e⟩ := group_loop ys [] (by rw [perm.length_eq]; exact fit) ord
  exact ⟨ys,items,h,run,e,fun p hp => (perm.count_eq _).symm.trans (occurrences e p hp)⟩

/-- Discharge both of bucket_top_k's former sort premises. For any bucket
    from the analyzed input, grouping and the bounded ranking agree with
    full executions of the extracted sort in the two different orders. -/
theorem sort_bucket {d : Nat} {rows : List Entry} {bs : List Bucket}
    (blocks : Blocks d rows bs) (b : Bucket) (mem : b ∈ bs)
    (n k : Std.Usize) (size : n.val = (texts b).length) :
    ∃ (ys : List String) (items ranked : List (Item String)) (avg : Key) (m : Std.Usize),
      sorting.sort (seq asc) (texts b) n = ok ys ∧
      ranking.frequencies groups ⟨ys,none,[]⟩ = ok ⟨[],none,items⟩ ∧
      Exact ys items ∧ (∀ p ∈ items, (texts b).count p.1 = p.2.val) ∧
      m.val = items.length ∧
      sorting.sort (seq (byRel ahead)) items m = ok ranked ∧
      ranked.Perm items ∧ ranked.Pairwise ahead ∧
      select k items.reverse = ok (ranked.take k.val) ∧
      planner.tail_average (key (b.count.val - weight (ranked.take k.val)))
        (key (items.length - (ranked.take k.val).length)) = ok avg ∧
      avg.val = (if (ranked.drop k.val).length = 0 then 0 else
        weight (ranked.drop k.val) ⌈/⌉ (ranked.drop k.val).length) := by
  obtain ⟨ys,h,perm,ord⟩ := ordered (· ≤ ·) (texts b) n size
  obtain ⟨items,ranked,avg,grouped,exactCounts,freq,p,o,sel,av,v⟩ :=
    bucket_top_k blocks b mem ys perm ord k
  have fit : items.length < 2^UScalarTy.Usize.numBits := by
    have le := distinct_le_mass items exactCounts.positive
    rw [mass,exactCounts.recover,perm.length_eq,← size] at le
    exact lt_of_le_of_lt le n.hBounds
  let m : Std.Usize := UScalar.ofNatCore _ fit
  have mv : m.val = items.length := UScalar.ofNatCore_val_eq _
  obtain ⟨zs,sortRank,pr,order⟩ := ordered ahead items m mv
  have eq := (pr.trans p.symm).eq_of_pairwise' order o
  exact ⟨ys,items,ranked,avg,m,h,grouped,exactCounts,freq,mv,eq ▸ sortRank,p,o,sel,av,v⟩

end Frequency

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Planner.Sorting
