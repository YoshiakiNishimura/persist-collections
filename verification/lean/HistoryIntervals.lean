import HistoryHolders

namespace PersistCollectionsProofKernel.HistoryIntervals
abbrev Range := Nat × Nat
def valid (r : Range) := r.1 ≤ r.2
def before (a b : Range) := a.1 ≤ b.1
def separate (a b : Range) := b.2 < a.1

-- Head is the Rust Vec's last interval. Endpoints are inclusive.
def push (stack : List Range) (r : Range) : List Range :=
  match stack with
  | [] => [r]
  | a :: rest =>
    if r.1 ≤ a.2 then (a.1, max a.2 r.2) :: rest else r :: stack

def hit (xs : List Range) (lo hi : Nat) :=
  ∃ r ∈ xs, r.1 ≤ hi ∧ lo ≤ r.2

structure Ready (stack pending : List Range) : Prop where
  good : ∀ r ∈ stack, valid r
  disjoint : stack.Pairwise separate
  bounds : ∀ a ∈ stack, ∀ r ∈ pending, before a r

theorem push_hit {stack : List Range} {r : Range}
    (low : ∀ a ∈ stack, before a r) {lo hi : Nat} (ok : lo ≤ hi) :
    hit (push stack r) lo hi ↔ hit stack lo hi ∨ (r.1 ≤ hi ∧ lo ≤ r.2) := by
  cases stack with
  | nil => simp [hit,push]
  | cons a rest =>
    have h := low a (by simp)
    unfold before at h
    by_cases e : r.1 ≤ a.2
    · simp [hit,push,e]; grind
    · simp [hit,push,e]; exact or_comm

theorem advance {stack rest : List Range} {r : Range}
    (inv : Ready stack (r::rest)) (v : valid r) (order : ∀ y ∈ rest, before r y) :
    Ready (push stack r) rest := by
  obtain ⟨good,dis,bounds⟩ := inv
  have old : ∀ a ∈ stack, ∀ y ∈ rest, before a y :=
    fun a ha y hy => bounds a ha y (List.mem_cons_of_mem _ hy)
  cases stack with
  | nil => exact ⟨by simpa [push] using v,by simp [push],by simpa [push] using order⟩
  | cons a tail =>
    obtain ⟨sep,sub⟩ := List.pairwise_cons.mp dis
    have va := good a (by simp)
    unfold valid at va
    simp only [push]
    split
    · constructor
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | mem
        · exact va.trans (Nat.le_max_left _ _)
        · exact good x (by simp [mem])
      · exact List.pairwise_cons.mpr ⟨sep,sub⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | mem
        · exact old a (by simp)
        · exact old x (by simp [mem])
    · next h =>
      constructor
      · simpa using And.intro v good
      · refine List.pairwise_cons.mpr ⟨?_,dis⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | mem
        · exact Nat.lt_of_not_ge h
        · exact Nat.lt_trans (sep x mem) (Nat.lt_of_le_of_lt va (Nat.lt_of_not_ge h))
      · simpa using And.intro order old

theorem fold {pending stack : List Range} (inv : Ready stack pending)
    (valids : ∀ r ∈ pending, valid r) (asc : pending.Pairwise before)
    {lo hi : Nat} (ok : lo ≤ hi) :
    Ready (pending.foldl push stack) [] ∧
    (hit (pending.foldl push stack) lo hi ↔ hit stack lo hi ∨ hit pending lo hi) := by
  induction pending generalizing stack with
  | nil => exact ⟨inv,by simp [hit]⟩
  | cons r rest ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp asc
    obtain ⟨ready,eq⟩ := ih (advance inv (valids r (by simp)) first)
      (fun x hx => valids x (by simp [hx])) tail
    refine ⟨ready,?_⟩
    rw [List.foldl_cons,eq,push_hit (fun a ha => inv.bounds a ha r (by simp)) ok]
    simp [hit,or_assoc]

def lookup (stack : List Range) (lo hi : Nat) : Bool :=
  (stack.find? (fun a => decide (a.1 ≤ hi))).any (fun a => decide (lo ≤ a.2))

theorem predecessor {xs : List Range} (ready : Ready xs []) (lo hi : Nat) :
    lookup xs lo hi = true ↔ hit xs lo hi := by
  induction xs with
  | nil => simp [lookup,hit]
  | cons a rest ih =>
    obtain ⟨sep,sub⟩ := List.pairwise_cons.mp ready.disjoint
    have v := ready.good a (by simp)
    unfold valid at v
    by_cases h : a.1 ≤ hi
    · simp only [lookup,List.find?_cons,decide_eq_true h,Option.any_some,decide_eq_true_eq]
      constructor
      · exact fun le => ⟨a,by simp,h,le⟩
      · rintro ⟨b,hb,_,le⟩
        rcases List.mem_cons.mp hb with rfl | mem
        · exact le
        · exact le.trans ((Nat.le_of_lt (sep b mem)).trans v)
    · have tail := ih ⟨fun b hb => ready.good b (by simp [hb]),sub,by simp⟩
      simpa [lookup,hit,h] using tail

structure Plan (ranges : List Range) where
  sorted : List Range
  perm : sorted.Perm ranges
  asc : sorted.Pairwise before
  good : ∀ r ∈ ranges, valid r

def search {ranges} (p : Plan ranges) (points : List Nat) (lo hi : Nat) :=
  lookup (p.sorted.foldl push []) lo hi ||
    points.any (fun k => decide (lo ≤ k ∧ k ≤ hi))

-- Contract of partition_point on the validated ascending block directory.
-- The first candidate can still miss if the key falls in a gap.
def includesKey (k : Nat) (b : Range) := decide (b.1 ≤ k ∧ k ≤ b.2)

theorem singletonBlocks (k : Nat) (left right : List Range)
    (low : ∀ b ∈ left, b.2 < k)
    (high : ∀ b ∈ right, k ≤ b.2)
    (ordered : right.Pairwise (fun a b => a.2 < b.1)) :
    (left ++ right).filter (includesKey k) =
      (right.take 1).filter (includesKey k) := by
  have empty : left.filter (includesKey k) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro b m
    simp [includesKey, Nat.not_le.mpr (low b m)]
  rw [List.filter_append, empty, List.nil_append]
  cases right with
  | nil => rfl
  | cons a rest =>
    have bound := high a (by simp)
    have gone : rest.filter (includesKey k) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro b m
      have lt := Nat.lt_of_le_of_lt bound ((List.pairwise_cons.mp ordered).1 b m)
      simp [includesKey, Nat.not_le.mpr lt]
    simp [List.filter_cons, gone]

-- Each step assumes the partition boundary on a validated suffix and
-- ascending points. A gap retains the candidate; a hit consumes it once.
def selected (keys : List Nat) (b : Range) :=
  keys.any (fun k => includesKey k b)

inductive Sparse : List Nat → List Range → List Range → Prop where
  | done (bs) : Sparse [] bs []
  | step {k : Nat} {ks : List Nat} {left right out : List Range}
      (asc : ∀ j ∈ ks, k ≤ j)
      (low : ∀ b ∈ left, b.2 < k)
      (next : Sparse ks right out)
      (gap : ∀ b ∈ right, k < b.1) :
      Sparse (k::ks) (left ++ right) out
  | found {k : Nat} {ks : List Nat} {left : List Range} {b : Range} {right out : List Range}
      (asc : ∀ j ∈ ks, k ≤ j)
      (low : ∀ a ∈ left, a.2 < k)
      (inside : includesKey k b = true)
      (next : Sparse ks right out)
      (afterKey : ∀ a ∈ right, k < a.1) :
      Sparse (k::ks) (left ++ b::right) (b::out)

theorem sparseExact {ks bs result} (run : Sparse ks bs result) :
    bs.filter (selected ks) = result := by
  have skip {k : Nat} {js : List Nat} {xs : List Range}
      (asc : ∀ j ∈ js, k ≤ j) (low : ∀ a ∈ xs, a.2 < k) :
      xs.filter (selected (k::js)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro a ha
    have lt := low a ha
    simp [selected, includesKey, List.any_eq_true]
    grind
  have rest {k : Nat} {js : List Nat} {xs : List Range}
      (high : ∀ a ∈ xs, k < a.1) :
      xs.filter (selected (k::js)) = xs.filter (selected js) := by
    apply List.filter_congr
    intro a ha
    simp [selected, includesKey, Nat.not_le.mpr (high a ha)]
  induction run with
  | done => simp [selected]
  | step asc low _ gap ih =>
    rw [List.filter_append, skip asc low, List.nil_append, rest gap, ih]
  | found asc low inside _ high ih =>
    rw [List.filter_append, skip asc low, List.nil_append,List.filter_cons,rest high,ih]
    simp [selected,inside]

-- The two partition points cut off a strict prefix and a strict suffix.
theorem rangeExact (q : Range) (left middle right : List Range)
    (low : ∀ b ∈ left, b.2 < q.1)
    (inside : ∀ b ∈ middle, q.1 ≤ b.2 ∧ b.1 ≤ q.2)
    (high : ∀ b ∈ right, q.2 < b.1) :
    (left ++ middle ++ right).filter
      (fun b => decide (q.1 ≤ b.2 ∧ b.1 ≤ q.2)) = middle := by
  rw [List.filter_append, List.filter_append, List.filter_eq_nil_iff.mpr,
      List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr]
  · simp
  · intro b hb
    simp [Nat.not_le.mpr (high b hb)]
  · intro b hb
    exact decide_eq_true (inside b hb)
  · intro b hb
    simp [Nat.not_le.mpr (low b hb)]

-- Each partition pair consumes the selected blocks even when a later
-- interval also hits the same block. Only the untouched suffix recurs.
inductive RangeWalk : List Range → List Range → List Range → Prop where
  | done (bs) : RangeWalk [] bs []
  | step {q : Range} {qs left middle right out : List Range}
      (asc : ∀ r ∈ qs, q.1 ≤ r.1)
      (low : ∀ b ∈ left, b.2 < q.1)
      (inside : ∀ b ∈ middle, q.1 ≤ b.2 ∧ b.1 ≤ q.2)
      (high : ∀ b ∈ right, q.2 < b.1)
      (rest : RangeWalk qs right out) :
      RangeWalk (q :: qs) (left ++ middle ++ right) (middle ++ out)

def touches (qs : List Range) (b : Range) :=
  qs.any fun q => decide (q.1 ≤ b.2 ∧ b.1 ≤ q.2)

theorem rangesExact {qs bs out} (w : RangeWalk qs bs out) :
    bs.filter (touches qs) = out := by
  induction w with
  | done => simp [touches]
  | @step q qs left middle right out asc low inside high rest ih =>
    have l : left.filter (touches (q :: qs)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro b hb
      have lt := low b hb
      simp only [touches, List.any_eq_true, List.mem_cons, decide_eq_true_eq]
      rintro ⟨r, hr, h, _⟩
      rcases hr with rfl | hr
      · omega
      · have := asc r hr; omega
    have m : middle.filter (touches (q :: qs)) = middle := by
      apply List.filter_eq_self.mpr
      intro b hb
      exact List.any_eq_true.mpr ⟨q, by simp, decide_eq_true (inside b hb)⟩
    have r : right.filter (touches (q :: qs)) = right.filter (touches qs) := by
      apply List.filter_congr
      intro b hb
      simp [touches, Nat.not_le.mpr (high b hb)]
    rw [List.filter_append, List.filter_append, l, m, r, ih, List.nil_append]

def requests (ranges : List Range) (points : List Nat) :=
  ranges ++ points.map (fun k => (k,k))

-- The two input cursors emit either a singleton or a whole interval.
-- RangeWalk carries the ordering and partition obligations separately.
inductive Interleave : List Nat → List Range → List Range → Prop where
  | done : Interleave [] [] []
  | point {ks rs qs k} (rest : Interleave ks rs qs) :
      Interleave (k :: ks) rs ((k,k) :: qs)
  | interval {ks rs qs r} (rest : Interleave ks rs qs) :
      Interleave ks (r :: rs) (r :: qs)

theorem mixedExact {ks rs qs bs out} (merge : Interleave ks rs qs)
    (walk : RangeWalk qs bs out) :
    bs.filter (touches (requests rs ks)) = out := by
  have mem : ∀ r, r ∈ qs ↔ r ∈ requests rs ks := by
    clear walk
    induction merge with
    | done => simp [requests]
    | point rest ih =>
      intro r
      rw [List.mem_cons, ih]
      simp only [requests, List.map_cons, List.mem_append, List.mem_cons]
      tauto
    | interval rest ih =>
      intro r
      rw [List.mem_cons, ih]
      simp [requests]
  rw [← rangesExact walk]
  apply List.filter_congr
  intro b _
  apply Bool.eq_iff_iff.mpr
  simp only [touches, List.any_eq_true, mem]

theorem search_spec {ranges} (p : Plan ranges) (points : List Nat)
    {lo hi : Nat} (ok : lo ≤ hi) :
    search p points lo hi = true ↔ hit (requests ranges points) lo hi := by
  obtain ⟨ready,eq⟩ := fold (stack := []) (pending := p.sorted)
    ⟨by simp,by simp,by simp⟩ (fun r hr => p.good r (p.perm.mem_iff.mp hr)) p.asc ok
  rw [search,Bool.or_eq_true,predecessor ready,eq]
  have empty : ¬ hit [] lo hi := by simp [hit]
  rw [or_iff_right empty,List.any_eq_true]
  constructor
  · rintro (⟨r,mem,h,l⟩ | ⟨k,mem,h⟩)
    · exact ⟨r,List.mem_append_left _ (p.perm.mem_iff.mp mem),h,l⟩
    · obtain ⟨l,u⟩ := of_decide_eq_true h
      exact ⟨(k,k),List.mem_append_right _ (List.mem_map_of_mem mem),u,l⟩
  · rintro ⟨r,mem,h,l⟩
    rcases List.mem_append.mp mem with m | m
    · exact .inl ⟨r,p.perm.mem_iff.mpr m,h,l⟩
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp m
      exact .inr ⟨k,hk,decide_eq_true ⟨l,h⟩⟩

open PersistCollections.BPlusTree.Cow.Sessions (Values)
open PersistCollections.BPlusTree.Cow.Sessions.MVCC
open PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection
open HistorySweep (K)
open HistoryHolders (Probes Covered live)

theorem conflict {floor retained full} (path : HistoryRounds.Timeline floor retained full)
    {xs pins o a d now} (scan : HistoryPins.Scan xs pins o) (ps : Probes a xs d)
    (covered : Covered a xs) (eq : floor.val = HistoryPins.oldest o now)
    {g : K} (held : live d g) (s : Values) (t : Trace) (q : Query t)
    {ranges} (p : Plan ranges) (points : List Nat) (req : q.ranges = requests ranges points)
    (validBlocks : ∀ z ∈ needed g.val retained, z.lo ≤ z.hi) :
    HistoryValid s (((needed g.val retained).filter
      (fun z => search p points z.lo z.hi)).map Segment.rows) t ↔
      Valid s (current s ((needed g.val full).map Segment.rows)) t := by
  rw [← HistoryHolders.conflict path scan ps covered eq held s t q]
  have same : (needed g.val retained).filter (fun z => search p points z.lo z.hi) =
      (needed g.val retained).filter (intersects q) := by
    apply List.filter_congr
    intro z hz
    apply Bool.eq_iff_iff.mpr
    rw [search_spec p points (validBlocks z hz),intersects,req]
    simp [hit,List.any_eq_true]
  rw [same]

end PersistCollectionsProofKernel.HistoryIntervals
