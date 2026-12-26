import Histogram
import Mathlib.Data.String.Basic

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Planner.Rank
open Aeneas Aeneas.Std Result Histogram

variable {α : Type} [LinearOrder α]
abbrev Item (α : Type) := α × Key
abbrev Cursor (α : Type) := List (Item α) × List (Item α)

def ahead (a b : Item α) : Prop :=
  b.2.val < a.2.val ∨ (a.2 = b.2 ∧ a.1 ≤ b.1)

instance (a b : Item α) : Decidable (ahead a b) := by unfold ahead; infer_instance
instance : _root_.Std.Total (ahead (α := α)) where
  total a b := by
    unfold ahead
    rcases lt_trichotomy a.2.val b.2.val with h|h|h
    · exact .inr (.inl h)
    · have e := UScalar.eq_of_val_eq h
      rcases le_total a.1 b.1 with l|l
      · exact .inl (.inr ⟨e,l⟩)
      · exact .inr (.inr ⟨e.symm,l⟩)
    · exact .inl (.inl h)

instance : IsTrans (Item α) ahead where
  trans a b c ab bc := by
    rcases ab with h|⟨e,u⟩ <;> rcases bc with g|⟨f,v⟩
    · exact .inl (lt_trans g h)
    · exact .inl (by rw [← f]; exact h)
    · exact .inl (by rw [e]; exact g)
    · exact .inr ⟨e.trans f,le_trans u v⟩

def cursor (x : Item α) : ranking.Ranking (Cursor α) where
  current s := match s.2 with
    | [] => ok none
    | y::_ => ok (some (y.2,decide (x.1 ≤ y.1)))
  advance s := match s.2 with
    | [] => fail .panic
    | y::ys => ok (s.1 ++ [y],ys)
  insert s := ok (s.1 ++ x::s.2,[])
  remove_last s := ok (s.1.dropLast,[])

theorem locate (x : Item α) (pre ys : List (Item α)) :
    ∃ pos, ranking.offer_loop (cursor x) (pre,ys) x.2 = ok pos ∧
      pos.1 ++ x::pos.2 = pre ++ ys.orderedInsert ahead x := by
  induction ys generalizing pre with
  | nil =>
    unfold ranking.offer_loop
    rw [loop]
    exact ⟨(pre,[]),by simp [ranking.offer_loop.body,cursor],rfl⟩
  | cons y ys ih =>
    unfold ranking.offer_loop
    rw [loop]
    have stop (h : ahead x y) : ranking.offer_loop.body (cursor x) x.2 (pre,y::ys) =
        ok (ControlFlow.done (pre,y::ys)) := by
      rcases h with less|⟨eq,le⟩
      · simp [ranking.offer_loop.body,cursor]; omega
      · simp [ranking.offer_loop.body,cursor,eq,le]
    by_cases h : ahead x y
    · rw [stop h,bind_ok,List.orderedInsert_cons_of_le ahead _ h]
      exact ⟨(pre,y::ys),rfl,rfl⟩
    · have go : ranking.offer_loop.body (cursor x) x.2 (pre,y::ys) =
          ok (ControlFlow.cont (pre ++ [y],ys)) := by
        have lt : ¬ x.2 > y.2 := fun l => h (.inl l)
        by_cases eq : x.2 = y.2
        · have ne : ¬ x.1 ≤ y.1 := fun le => h (.inr ⟨eq,le⟩)
          simp [ranking.offer_loop.body,cursor,eq,ne]
        · change ¬ y.2.val < x.2.val at lt
          simp [ranking.offer_loop.body,cursor,lt,eq]
      obtain ⟨pos,r,v⟩ := ih (pre ++ [y])
      rw [go,bind_ok,List.orderedInsert_of_not_le ahead _ h]
      exact ⟨pos,r,by simpa using v⟩

theorem offer (x : Item α) (ys : List (Item α)) (n k : Std.Usize)
    (size : n.val = ys.length) (le : ys.length ≤ k.val) :
    ranking.offer (cursor x) ([],ys) x.2 n k =
      ok ((ys.orderedInsert ahead x).take k.val,[]) := by
  obtain ⟨pos,r,v⟩ := locate x [] ys
  rw [List.nil_append] at v
  unfold ranking.offer
  rw [r,bind_ok]
  simp only [cursor,bind_ok,v]
  split
  next same =>
    subst n
    rw [List.dropLast_eq_take,List.orderedInsert_length,size,Nat.add_sub_cancel]
  next ne =>
    have lt : ys.length < k.val := by
      have : n.val ≠ k.val := fun eq => ne (UScalar.eq_of_val_eq eq)
      omega
    rw [List.take_of_length_le (by rw [List.orderedInsert_length]; omega)]

theorem trim (x : Item α) (ys : List (Item α)) (k : Nat) :
    ((ys.take k).orderedInsert ahead x).take k = (ys.orderedInsert ahead x).take k := by
  induction ys generalizing k with
  | nil => simp
  | cons y ys ih =>
    cases k with
    | zero => simp
    | succ k =>
      by_cases h : ahead x y
      · cases k <;> simp [List.orderedInsert_cons,h,List.take_take]
      · simp [List.orderedInsert_cons,h,ih]

/-- Model the caller's left fold with the newest input at the head. -/
def select (k : Std.Usize) : List (Item α) → Result (List (Item α))
  | [] => ok []
  | x::xs => do
    let prev ← select k xs
    if fit : prev.length < 2^UScalarTy.Usize.numBits then
      let s ← ranking.offer (cursor x) ([],prev) x.2 (UScalar.ofNatCore _ fit) k
      ok s.1
    else fail .panic

theorem top (k : Std.Usize) (xs : List (Item α)) :
    select k xs = ok ((xs.insertionSort ahead).take k.val) := by
  induction xs with
  | nil => simp [select]
  | cons x xs ih =>
    rw [select,ih,bind_ok]
    have le : ((xs.insertionSort ahead).take k.val).length ≤ k.val := by simp
    rw [dite_eq_left (lt_of_le_of_lt le k.hBounds),offer _ _ _ _ (UScalar.ofNatCore_val_eq _) le,
      bind_ok,trim,List.insertionSort_cons]

theorem top_k (k : Std.Usize) (xs : List (Item α)) :
    ∃ ordered : List (Item α), ordered.Perm xs ∧ ordered.Pairwise ahead ∧
      select k xs.reverse = ok (ordered.take k.val) ∧
      (ordered.take k.val).length = min k.val xs.length := by
  have perm := (List.perm_insertionSort ahead xs.reverse).trans (List.reverse_perm xs)
  exact ⟨_,perm,List.pairwise_insertionSort _ _,top k _,by rw [List.length_take,perm.length_eq]⟩

structure Runs (α : Type) where
  input : List α
  active : Option α
  output : List (Item α)

def groups : ranking.Runs (Runs α) where
  start s := match s.input with
    | [] => ok (false,s)
    | x::xs => ok (true,⟨xs,some x,s.output⟩)
  consume_equal s := match s.input,s.active with
    | x::xs,some a => if x = a then ok (true,⟨xs,some a,s.output⟩) else ok (false,s)
    | _,_ => ok (false,s)
  emit s n := match s.active with
    | none => fail .panic
    | some a => ok ⟨s.input,none,s.output ++ [(a,n)]⟩

theorem run (a : α) (xs : List α) (out : List (Item α)) (n : Key)
    (fit : n.val + xs.length ≤ limit) (sorted : (a::xs).Pairwise (· ≤ ·)) :
    ∃ (ys : List α) (m : Key), ranking.count_run_loop groups ⟨xs,some a,out⟩ n =
      ok (⟨ys,some a,out⟩,m) ∧
      xs = List.replicate (m.val-n.val) a ++ ys ∧ n.val ≤ m.val ∧
      ys.Pairwise (· ≤ ·) ∧ ∀ y ∈ ys, a < y := by
  induction xs generalizing n with
  | nil =>
    unfold ranking.count_run_loop
    rw [loop]
    exact ⟨[],n,by simp [ranking.count_run_loop.body,groups]⟩
  | cons x xs ih =>
    unfold ranking.count_run_loop
    rw [loop]
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sorted
    by_cases eq : x = a
    · subst x
      rw [List.length_cons] at fit
      obtain ⟨t,e,tv⟩ := addS n 1#u64 (by
        change n.val+1 < 18446744073709551616; unfold limit at fit; omega)
      change t.val = n.val+1 at tv
      obtain ⟨ys,m,h,rep,le,sy,gt⟩ := ih t (by omega) tail
      refine ⟨ys,m,?_,?_,by omega,sy,gt⟩
      · have step : ranking.count_run_loop.body groups ⟨a::xs,some a,out⟩ n =
            ok (ControlFlow.cont (⟨xs,some a,out⟩,t)) := by
          simp [ranking.count_run_loop.body,groups,e]
        simp only [step,bind_ok]
        exact h
      · rw [show m.val-n.val = (m.val-t.val)+1 by omega,List.replicate_succ,rep]
        rfl
    · refine ⟨x::xs,n,by simp [ranking.count_run_loop.body,groups,eq],by simp,le_rfl,tail,?_⟩
      have lt := lt_of_le_of_ne (head x (by simp)) (Ne.symm eq)
      intro y hy
      rcases List.mem_cons.mp hy with rfl|mem
      · exact lt
      · exact lt_of_lt_of_le lt ((List.pairwise_cons.mp tail).1 _ mem)

def expand (items : List (Item α)) := items.flatMap fun p => List.replicate p.2.val p.1

structure Exact (xs : List α) (items : List (Item α)) : Prop where
  ordered : items.Pairwise (fun a b => a.1 < b.1)
  positive : ∀ p ∈ items, 0 < p.2.val
  recover : expand items = xs

theorem member {xs : List α} {items : List (Item α)} (exactCounts : Exact xs items)
    (p : Item α) (mem : p ∈ items) : p.1 ∈ xs := by
  rw [← exactCounts.recover]
  exact List.mem_flatMap.mpr ⟨p,mem,by simp [ne_of_gt (exactCounts.positive p mem)]⟩

theorem group_loop (xs : List α) (out : List (Item α))
    (fit : xs.length ≤ limit) (sorted : xs.Pairwise (· ≤ ·)) :
    ∃ items, ranking.frequencies_loop groups ⟨xs,none,out⟩ = ok ⟨[],none,out ++ items⟩ ∧
      Exact xs items := by
  induction len : xs.length using Nat.strong_induction_on generalizing xs out with
  | ind len ih =>
    unfold ranking.frequencies_loop
    rw [loop]
    cases xs with
    | nil => exact ⟨[],by simp [ranking.frequencies_loop.body,groups],⟨by simp,by simp,rfl⟩⟩
    | cons a xs =>
      rw [List.length_cons] at fit len
      obtain ⟨ys,m,h,rep,le,sy,gt⟩ := run a xs out 1#u64 (by simp; omega) sorted
      change 1 ≤ m.val at le
      change xs = List.replicate (m.val-1) a ++ ys at rep
      have l := congrArg List.length rep
      simp only [List.length_append,List.length_replicate] at l
      obtain ⟨items,rec,ex⟩ := ih ys.length (by omega) ys (out ++ [(a,m)]) (by omega) sy rfl
      refine ⟨(a,m)::items,?_,⟨?_,?_,?_⟩⟩
      · have step : ranking.frequencies_loop.body groups ⟨a::xs,none,out⟩ =
            ok (ControlFlow.cont ⟨ys,none,out ++ [(a,m)]⟩) := by
          simp only [ranking.frequencies_loop.body,groups,bind_ok,uncurry,↓reduceIte,ranking.count_run]
          simp only [groups] at h
          simp only [h,bind_ok,uncurry]
        rw [step,bind_ok]
        rw [List.append_assoc,List.cons_append,List.nil_append] at rec
        exact rec
      · exact List.pairwise_cons.mpr ⟨fun p mem => gt p.1 (member ex p mem),ex.ordered⟩
      · intro p mem
        rcases List.mem_cons.mp mem with rfl|mem
        · exact le
        · exact ex.positive _ mem
      · change List.replicate m.val a ++ expand items = a::xs
        rw [ex.recover,rep]
        conv => lhs; rw [show m.val = (m.val-1)+1 by omega,List.replicate_succ]
        rfl

theorem counts (xs : List α) (fit : xs.length ≤ limit) :
    ∃ items, ranking.frequencies groups ⟨xs.insertionSort (· ≤ ·),none,[]⟩ = ok ⟨[],none,items⟩ ∧
      Exact (xs.insertionSort (· ≤ ·)) items := by
  obtain ⟨items,r,e⟩ := group_loop (xs.insertionSort (· ≤ ·)) [] (by simpa) (List.pairwise_insertionSort _ _)
  exact ⟨items,r,e⟩

theorem occurrences {items : List (Item α)} {xs : List α} (e : Exact xs items)
    (p : Item α) (mem : p ∈ items) : xs.count p.1 = p.2.val := by
  rw [← e.recover]
  have ord := e.ordered
  clear e
  induction items with
  | nil => simp at mem
  | cons q qs ih =>
    obtain ⟨lt,tail⟩ := List.pairwise_cons.mp ord
    change (List.replicate q.2.val q.1 ++ expand qs).count p.1 = _
    rw [List.count_append]
    rcases List.mem_cons.mp mem with rfl|mem
    · have absent : p.1 ∉ expand qs := by
        intro h
        obtain ⟨r,hr,rep⟩ := List.mem_flatMap.mp h
        have eq := (List.mem_replicate.mp rep).2
        exact (ne_of_lt (lt r hr)) eq
      simp [List.count_eq_zero_of_not_mem absent]
    · have ne := ne_of_lt (lt p mem)
      simp [List.count_replicate,ne,ih mem tail]

def weight (items : List (Item α)) := (items.map fun p => p.2.val).sum

omit [LinearOrder α] in
theorem mass (items : List (Item α)) : weight items = (expand items).length := by
  induction items with
  | nil => rfl
  | cons x xs ih => simp [weight,expand] at ih ⊢


theorem summary (values sorted : List α) (fit : values.length ≤ limit)
    (perm : sorted.Perm values) (asc : sorted.Pairwise (· ≤ ·)) (k : Std.Usize) :
    ∃ (items ordered : List (Item α)),
      ranking.frequencies groups ⟨sorted,none,[]⟩ = ok ⟨[],none,items⟩ ∧
      Exact sorted items ∧
      (∀ p ∈ items, values.count p.1 = p.2.val) ∧
      ordered.Perm items ∧ ordered.Pairwise ahead ∧
      select k items.reverse = ok (ordered.take k.val) ∧
      values.length - weight (ordered.take k.val) = weight (ordered.drop k.val) ∧
      items.length - (ordered.take k.val).length = (ordered.drop k.val).length := by
  obtain ⟨items,h,e⟩ := group_loop sorted [] (by rw [perm.length_eq]; exact fit) asc
  obtain ⟨ordered,po,rank,sel,_⟩ := top_k k items
  refine ⟨items,ordered,h,e,fun p hp => (perm.count_eq _).symm.trans (occurrences e p hp),
    po,rank,sel,?_,by simp [po.length_eq]; omega⟩
  have eq : weight ordered = values.length := by
    have w : weight ordered = weight items := (po.map (fun (p : Item α) => p.2.val)).sum_eq
    rw [w,mass,e.recover,perm.length_eq]
  have split : weight (ordered.take k.val) + weight (ordered.drop k.val) = weight ordered := by
    unfold weight
    rw [← List.sum_append,← List.map_append,List.take_append_drop]
  omega


omit [LinearOrder α] in
theorem distinct_le_mass (items : List (Item α)) (pos : ∀ p ∈ items, 0 < p.2.val) :
    items.length ≤ weight items := by
  induction items with
  | nil => exact le_rfl
  | cons p ps ih =>
    have h := pos p (by simp)
    have le := ih (fun q m => pos q (by simp [m]))
    change (p::ps).length ≤ p.2.val + weight ps
    rw [List.length_cons]; omega

theorem bucket_size {d : Nat} {rows : List Entry} {bs : List Bucket}
    (blocks : Blocks d rows bs) (b : Bucket) (mem : b ∈ bs) :
    b.members.length = b.count.val := by
  induction blocks with
  | nil => simp at mem
  | cons x xs m bs count tail ih =>
    rcases List.mem_cons.mp mem with rfl|h
    · simp [count,Nat.add_comm]
    · exact ih h

def texts (b : Bucket) := b.members.map Entry.text

/-- This is the same Blocks witness returned by Histogram.analyze_to_plan.
    Sorting is specified only by permutation and ascending order. -/
theorem bucket_top_k {d : Nat} {rows : List Entry} {bs : List Bucket}
    (blocks : Blocks d rows bs) (b : Bucket) (mem : b ∈ bs)
    (sorted : List String) (perm : sorted.Perm (texts b)) (asc : sorted.Pairwise (· ≤ ·))
    (k : Std.Usize) :
    ∃ (items ordered : List (Item String)) (avg : Key),
      ranking.frequencies groups ⟨sorted,none,[]⟩ = ok ⟨[],none,items⟩ ∧
      Exact sorted items ∧
      (∀ p ∈ items, (texts b).count p.1 = p.2.val) ∧
      ordered.Perm items ∧ ordered.Pairwise ahead ∧
      select k items.reverse = ok (ordered.take k.val) ∧
      planner.tail_average (key (b.count.val - weight (ordered.take k.val)))
        (key (items.length - (ordered.take k.val).length)) = ok avg ∧
      avg.val = (if (ordered.drop k.val).length = 0 then 0 else
        weight (ordered.drop k.val) ⌈/⌉ (ordered.drop k.val).length) := by
  have size : (texts b).length = b.count.val := by simp [texts,bucket_size blocks b mem]
  have fit := bound b.count
  obtain ⟨items,ordered,h,e,freq,po,rank,sel,wt,ct⟩ :=
    summary (texts b) sorted (by omega) perm asc k
  have total : weight items = b.count.val := by rw [mass,e.recover,perm.length_eq,size]
  have distinct := distinct_le_mass items e.positive
  rw [size] at wt
  have w : weight (ordered.drop k.val) ≤ limit := by omega
  have c : (ordered.drop k.val).length ≤ limit := by omega
  obtain ⟨avg,computed,eq⟩ := average (key (weight (ordered.drop k.val)))
    (key (ordered.drop k.val).length)
  refine ⟨items,ordered,avg,h,e,freq,po,rank,sel,by rw [wt,ct]; exact computed,?_⟩
  simpa only [key,UScalar.ofNatCore_val_eq,min_eq_right w,min_eq_right c] using eq

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Planner.Rank
