import HistoryIntervals

namespace PersistCollectionsProofKernel.HistoryBlocks
open PersistCollections.BPlusTree.Cow.Sessions (Change Values)
open PersistCollections.BPlusTree.Cow.Sessions.MVCC
open PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection

structure Bucket where
  key : Nat
  rows : List Change
  same : ∀ e ∈ rows, e.1 = key

def lt (a b : Bucket) := a.key < b.key

theorem fences (a : Bucket) (xs : List Bucket) (asc : (a::xs).Pairwise lt)
    (b : Bucket) (mem : b ∈ a::xs) :
    a.key ≤ b.key ∧ b.key ≤ ((a::xs).getLast (by simp)).key := by
  induction xs generalizing a b with
  | nil => simp at mem; subst b; simp
  | cons c cs ih =>
    obtain ⟨low,tail⟩ := List.pairwise_cons.mp asc
    have ac : a.key ≤ c.key := Nat.le_of_lt (low c (by simp))
    rcases List.mem_cons.mp mem with rfl | h
    · exact ⟨Nat.le_refl _,ac.trans (ih c tail c (by simp)).2⟩
    · exact ⟨Nat.le_of_lt (low b h),(ih c tail b h).2⟩

def block (base : Nat) (a : Bucket) (xs : List Bucket) (asc : (a::xs).Pairwise lt) :
    Segment where
  base := base
  lo := a.key
  hi := ((a::xs).getLast (by simp)).key
  rows := (a::xs).flatMap Bucket.rows
  covers := by
    intro e he
    obtain ⟨b,hb,row⟩ := List.mem_flatMap.mp he
    rw [b.same e row]
    exact fences a xs asc b hb

def pack (base : Nat) (xs : List Bucket) (asc : xs.Pairwise lt) : List Segment :=
  match xs with
  | [] => []
  | a::rest =>
    block base a (rest.take 31) (show ((a::rest).take 32).Pairwise lt from asc.take) ::
      pack base (rest.drop 31) (List.pairwise_cons.mp asc).2.drop
termination_by xs.length
decreasing_by simp

theorem layout (base : Nat) (xs : List Bucket) (asc : xs.Pairwise lt) :
    (pack base xs asc).flatMap Segment.rows = xs.flatMap Bucket.rows ∧
    (∀ z ∈ pack base xs asc, z.base = base ∧ z.lo ≤ z.hi ∧ ∃ k ∈ xs, z.lo = k.key) ∧
    (pack base xs asc).Pairwise (fun x y => x.hi < y.lo) := by
  cases xs with
  | nil => simp [pack]
  | cons a rest =>
    have tail := (List.pairwise_cons.mp asc).2
    obtain ⟨rows,valid,sep⟩ := layout base (rest.drop 31) tail.drop
    rw [pack]
    refine ⟨?_,?_,?_⟩
    · rw [List.flatMap_cons,rows]
      simp only [block,List.flatMap_cons, List.append_assoc,← List.flatMap_append,List.take_append_drop]
    · intro z hz
      rcases List.mem_cons.mp hz with eq | mem
      · subst z
        exact ⟨rfl,(fences a (rest.take 31) (show ((a::rest).take 32).Pairwise lt from asc.take)
          a (by simp)).2,a,by simp,rfl⟩
      · obtain ⟨b,h,k,hk,e⟩ := valid z mem
        exact ⟨b,h,k,List.mem_cons_of_mem _ (List.mem_of_mem_drop hk),e⟩
    · refine List.pairwise_cons.mpr ⟨?_,sep⟩
      intro z hz
      obtain ⟨_,_,k,hk,e⟩ := valid z hz
      rw [e]
      have split : ((a::rest.take 31) ++ rest.drop 31).Pairwise lt := by simpa using asc
      exact (List.pairwise_append.mp split).2.2 _ (List.getLast_mem _) k hk
termination_by xs.length
decreasing_by simp_wf; simp_all

structure Generation where
  base : Nat
  keys : List Bucket
  asc : keys.Pairwise lt

def blocks (v : Generation) := pack v.base v.keys v.asc
def journal (vs : List Generation) := vs.flatMap blocks

-- The valid portion is replaced by each complete read. Spare capacity
-- may retain arbitrary bytes and is never passed to the checked decoder.
def scratchRead (decode : List UInt8 → Option Generation) :
    List UInt8 → List (List UInt8) → List (Option Generation)
  | _, [] => []
  | buf, bytes :: rest =>
    let storage := bytes ++ buf.drop bytes.length
    decode (storage.take bytes.length) :: scratchRead decode storage rest

theorem scratchJournal (decode : List UInt8 → Option Generation)
    (buf : List UInt8) (reads : List (List UInt8)) :
    scratchRead decode buf reads = reads.map decode := by
  induction reads generalizing buf with
  | nil => rfl
  | cons bytes rest ih => simp [scratchRead, ih]

theorem replay (vs : List Generation) (b : Nat) :
    (needed b (journal vs)).flatMap Segment.rows =
    (vs.filter (fun v => decide (b ≤ v.base))).flatMap (fun v => v.keys.flatMap Bucket.rows) := by
  induction vs with
  | nil => simp [journal,needed]
  | cons v vs ih =>
    have part := layout v.base v.keys v.asc
    have same : needed b (blocks v) = if b ≤ v.base then blocks v else [] := by
      unfold needed
      split
      next h =>
        apply List.filter_eq_self.mpr
        intro z hz
        exact decide_eq_true (by rw [(part.2.1 z hz).1]; exact h)
      next h =>
        apply List.filter_eq_nil_iff.mpr
        intro z hz
        simp [(part.2.1 z hz).1,h]
    have eq : needed b (journal (v::vs)) = needed b (blocks v) ++ needed b (journal vs) := by
      simp [needed,journal]
    rw [eq,same,List.flatMap_append,ih]
    by_cases h : b ≤ v.base <;> simp [h,blocks,part.1]

theorem retained_rows {b retained full} (path : HistoryRounds.Timeline b retained full) :
    ∀ z ∈ retained, z ∈ full := by
  induction path with
  | start => exact fun _ h => h
  | publish _ batch ih =>
    intro z hz
    exact List.mem_append.mpr ((List.mem_append.mp hz).imp_left (ih z))
  | advance _ _ ih => exact ih
  | unordered _ _ _ _ _ ih | idle _ _ _ _ _ ih =>
    exact fun z hz => ih z (List.mem_filter.mp hz).1
  | sweep _ runs ih =>
    have sub : ∀ {g log reports out}, HistoryRounds.Rounds g log reports out →
        ∀ z ∈ out, z ∈ log := by
      intro g log reports out r
      induction r with
      | done => exact fun _ h => h
      | step _ _ _ _ _ _ recStep => exact fun z hz => (List.mem_filter.mp (recStep z hz)).1
    exact fun z hz => ih z (sub runs z hz)

open PersistCollections.BPlusTree.Cow.Sessions (run)
open HistoryHolders (Probes Covered live)
open HistoryIntervals (Plan requests search)
open HistorySweep (K)

theorem flatten_run (s : Values) (zs : List Segment) :
    current s (zs.map Segment.rows) = run s (zs.flatMap Segment.rows) := by
  induction zs generalizing s with
  | nil => rfl
  | cons z zs ih => simp [current,ih,run,List.foldl_append]

theorem conflict {floor retained vs} (path : HistoryRounds.Timeline floor retained (journal vs))
    {xs pins o a d now} (scan : HistoryPins.Scan xs pins o) (ps : Probes a xs d)
    (covered : Covered a xs) (eq : floor.val = HistoryPins.oldest o now)
    {g : K} (held : live d g) (s : Values) (t : Trace) (q : Query t)
    {ranges} (p : Plan ranges) (points : List Nat) (req : q.ranges = requests ranges points) :
    HistoryValid s (((needed g.val retained).filter
      (fun z => search p points z.lo z.hi)).map Segment.rows) t ↔
      Valid s (run s ((vs.filter (fun v => decide (g.val ≤ v.base))).flatMap
        (fun v => v.keys.flatMap Bucket.rows))) t := by
  have valid : ∀ z ∈ needed g.val retained, z.lo ≤ z.hi := by
    intro z hz
    have mem := retained_rows path z (List.mem_filter.mp hz).1
    obtain ⟨v,_,inside⟩ := List.mem_flatMap.mp mem
    exact ((layout v.base v.keys v.asc).2.1 z inside).2.1
  rw [HistoryIntervals.conflict path scan ps covered eq held s t q p points req valid,
    flatten_run,replay]

-- One step of the read-set cursor. All later emitted keys retain
-- membership in the suffix, including the current key on equality.
theorem pointCursor (ps : List Nat) (sorted : ps.Pairwise (· < ·)) (k : Nat) :
    let rest := ps.dropWhile (· < k)
    (rest.head? = some k ↔ k ∈ ps) ∧
      ∀ j ≥ k, (j ∈ rest ↔ j ∈ ps) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp sorted
    by_cases h : p < k
    · obtain ⟨hit, keep⟩ := ih tail
      simp only [List.dropWhile_cons, decide_eq_true_eq, h, ite_true, List.mem_cons]
      exact ⟨by simpa [show k ≠ p by omega] using hit,
        fun j hj => by simpa [show j ≠ p by omega] using keep j hj⟩
    · have absent : k ∉ ps := fun mem => h (first k mem)
      simp [h, absent, eq_comm]

def blockHit (xs : List (Nat × Nat)) (lo hi : Nat) : Prop :=
  ∃ x ∈ xs, x.1 ≤ hi ∧ lo ≤ x.2

-- Only the lower fences are ordered. Nested intervals are allowed.
theorem denseCursor (xs : List (Nat × Nat))
    (ordered : xs.Pairwise (fun a b => a.1 ≤ b.1)) (k high : Nat) :
    let rest := xs.dropWhile (fun x => x.2 < k)
    ((∃ x, rest.head? = some x ∧ x.1 ≤ high) ↔ blockHit xs k high) ∧
      ∀ j ≥ k, ∀ upper, (blockHit rest j upper ↔ blockHit xs j upper) := by
  induction xs with
  | nil => simp [blockHit]
  | cons p xs ih =>
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp ordered
    by_cases expired : p.2 < k
    · have skip (j : Nat) (hj : k ≤ j) (u : Nat) : blockHit (p :: xs) j u ↔ blockHit xs j u := by
        simp [blockHit, show ¬ j ≤ p.2 by omega]
      simp only [List.dropWhile_cons, decide_eq_true_eq, expired, ite_true]
      exact ⟨(ih tail).1.trans (skip k (by omega) high).symm,
        fun j hj u => ((ih tail).2 j hj u).trans (skip j hj u).symm⟩
    · simp only [List.dropWhile_cons, decide_eq_true_eq, expired, ite_false]
      refine ⟨?_, fun _ _ _ => True.intro⟩
      simp only [List.head?_cons, Option.some.injEq]
      constructor
      · rintro ⟨x, rfl, h⟩
        exact ⟨p, by simp, h, by omega⟩
      · rintro ⟨x, hx, h, _⟩
        refine ⟨p, rfl, ?_⟩
        rcases List.mem_cons.mp hx with rfl | mem
        · exact h
        · exact Nat.le_trans (first x mem) h

def rangeHit (xs : List (Nat × Nat)) (k : Nat) : Prop := blockHit xs k k

theorem intervalCursor (xs : List (Nat × Nat))
    (ordered : xs.Pairwise (fun a b => a.1 ≤ b.1)) (k : Nat) :
    let rest := xs.dropWhile (fun x => x.2 < k)
    ((∃ x, rest.head? = some x ∧ x.1 ≤ k) ↔ rangeHit xs k) ∧
      ∀ j ≥ k, (rangeHit rest j ↔ rangeHit xs j) := by
  obtain ⟨hit, keep⟩ := denseCursor xs ordered k k
  exact ⟨hit, fun j hj => keep j hj j⟩

/-- Each selected block inside one bounded read has its original bytes,
    hence the same checksum and decoder input. -/
theorem groupSlice (file : List UInt8) (start size off len : Nat)
    (inside : off + len ≤ size) :
    ((((file.drop start).take size).drop off).take len) =
      (file.drop (start + off)).take len := by
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]

-- Compare a borrowed record within a grouped read to a fresh buffer
-- populated in arbitrary chunks. The observer includes all codec checks.
theorem sliceDecode {α : Type} (decode : List UInt8 → α)
    (file : List UInt8) (start size off len skip n : Nat)
    (inside : off + len ≤ size) (chunks : List (List UInt8))
    (read : chunks.flatten =
      (((file.drop (start + off)).take len).drop skip).take n) :
    decode ((((((file.drop start).take size).drop off).take len).drop skip).take n) =
      decode (chunks.foldl (· ++ ·) []) := by
  have copy : ∀ (xs : List (List UInt8)) (acc : List UInt8),
      xs.foldl (· ++ ·) acc = acc ++ xs.flatten := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih => intro acc; simp [ih]
  rw [groupSlice file start size off len inside, copy, List.nil_append, read]

-- Specialize to the entire index, including downstream generation,
-- directory validation and lookup, with errors in the result type.
theorem directorySlice {α β : Type} (decode : List UInt8 → α) (check : α → β)
    (index : List UInt8) (chunks : List (List UInt8))
    (read : chunks.flatten = index) :
    check (decode index) = check (decode (chunks.foldl (· ++ ·) [])) := by
  simpa using sliceDecode (fun bytes => check (decode bytes)) index 0 index.length
    0 index.length 0 index.length (by omega) chunks (by simpa using read)

-- One extension across a gap preserves the amplification bound.
-- The later selected block starts after the gap, regardless of its bytes.
theorem gapSlice (file : List UInt8) (start span useful gap len : Nat)
    (prior : span ≤ 2 * useful) (charge : gap ≤ len)
    (fits : span + gap + len ≤ 16384) :
    let size := span + gap + len
    size ≤ min 16384 (2 * (useful + len)) ∧
      ((((file.drop start).take size).drop (span + gap)).take len) =
        (file.drop (start + (span + gap))).take len := by
  intro size
  exact ⟨by unfold size; omega, groupSlice file start size (span + gap) len (Nat.le_refl _)⟩

-- Under the ordered merge contract, singleton ranges represent points.
theorem mixedProbe (xs ranges : List (Nat × Nat)) (points : List Nat)
    (ordered : xs.Pairwise (fun a b => a.1 ≤ b.1))
    (merged : ∀ x, x ∈ xs ↔ x ∈ ranges ∨ (x.1 ∈ points ∧ x.1 = x.2)) (k : Nat) :
    let rest := xs.dropWhile (fun x => x.2 < k)
    ((∃ x, rest.head? = some x ∧ x.1 ≤ k) ↔ k ∈ points ∨ rangeHit ranges k) ∧
      ∀ j ≥ k, (rangeHit rest j ↔ j ∈ points ∨ rangeHit ranges j) := by
  have spec (j : Nat) : rangeHit xs j ↔ j ∈ points ∨ rangeHit ranges j := by
    constructor
    · rintro ⟨x, hx, lo, hi⟩
      rcases (merged x).mp hx with h | ⟨mem, eq⟩
      · exact Or.inr ⟨x,h,lo,hi⟩
      · exact Or.inl ((show x.1 = j by omega) ▸ mem)
    · rintro (h | ⟨x,h,lo,hi⟩)
      · exact ⟨(j,j), (merged _).mpr (Or.inr ⟨h,rfl⟩), Nat.le_refl j, Nat.le_refl j⟩
      · exact ⟨x,(merged _).mpr (Or.inl h),lo,hi⟩
  obtain ⟨hit,keep⟩ := intervalCursor xs ordered k
  exact ⟨hit.trans (spec k), fun j h => (keep j h).trans (spec j)⟩

-- A retained interval absorbs an overlapping successor without changing membership.
theorem absorbOverlap (a b c d k : Nat) (ordered : a ≤ c) (overlap : c ≤ b) :
    (a ≤ k ∧ k ≤ max b d) ↔ ((a ≤ k ∧ k ≤ b) ∨ (c ≤ k ∧ k ≤ d)) := by
  omega

-- Fixed snapshots give each inclusive scan a fixed comparison result.
-- One Vec::dedup step preserves even the first conflicting range.
theorem duplicateScan {α : Type} (conflict : α → Bool) (before after : List α) (r : α) :
    (before ++ r :: r :: after).find? conflict =
      (before ++ r :: after).find? conflict := by
  induction before with
  | nil =>
    cases h : conflict r <;> simp [List.find?, h]
  | cons a xs ih =>
    cases h : conflict a <;> simp [List.find?, h, ih]

-- Serialize attempts at the validation point. None is a rejected capture.
-- A successful increment must have read the current counter.
def counterReplies (n : Nat) : List (Option Nat) → List Nat
  | [] => []
  | seen :: rest =>
    if seen = some n then (n+1) :: counterReplies (n+1) rest
    else counterReplies n rest

theorem counterSequence (attempts : List (Option Nat)) (n : Nat) :
    counterReplies n attempts = List.range' (n+1) (counterReplies n attempts).length := by
  induction attempts generalizing n with
  | nil => rfl
  | cons seen rest ih =>
    rw [counterReplies]
    split
    · rw [List.length_cons, List.range'_succ]
      exact congrArg (List.cons (n+1)) (ih (n+1))
    · exact ih n

theorem equalQuota (a b : List (Option Nat)) (n : Nat)
    (quota : (counterReplies n a).length = (counterReplies n b).length) :
    counterReplies n a = counterReplies n b := by
  exact (counterSequence a n).trans ((congrArg (List.range' (n+1) ·) quota).trans
    (counterSequence b n).symm)

end PersistCollectionsProofKernel.HistoryBlocks
