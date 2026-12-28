import HistoryBlocks

namespace PersistCollectionsProofKernel.HistoryBuckets
open PersistCollections.BPlusTree.Cow.Sessions (Change Values put run)
open PersistCollections.BPlusTree.Cow.Sessions.MVCC
open HistoryBlocks (Bucket Generation)

abbrev Table := Nat → List Change
def append (m : Table) (e : Change) : Table :=
  fun k => if k = e.1 then m k ++ [e] else m k
def atKey (k : Nat) (xs : List Change) := xs.filter (fun e => decide (k = e.1))

theorem lookup (m : Table) (xs : List Change) (k : Nat) :
    xs.foldl append m k = m k ++ atKey k xs := by
  induction xs generalizing m with
  | nil => simp [atKey]
  | cons e xs ih =>
    rw [List.foldl_cons,ih]
    by_cases h : k = e.1 <;> simp [append,atKey,h]

def bucket (xs : List Change) (k : Nat) : Bucket where
  key := k
  rows := xs.foldl append (fun _ => []) k
  same := by
    intro e he
    rw [lookup,List.nil_append] at he
    exact (of_decide_eq_true (List.mem_filter.mp he).2).symm

theorem select (xs : List Change) (k : Nat) (keys : List Nat) (nd : keys.Nodup) :
    atKey k ((keys.map (bucket xs)).flatMap Bucket.rows) =
      if k ∈ keys then atKey k xs else [] := by
  induction keys with
  | nil => simp [atKey]
  | cons a rest ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have eq : atKey k ((bucket xs a).rows) = if k = a then atKey k xs else [] := by
      simp only [bucket,lookup,List.nil_append,atKey,List.filter_filter]
      by_cases h : k = a
      · simp [h]
      · rw [ite_eq_right h]
        apply List.filter_eq_nil_iff.mpr
        intro e _
        simp; grind
    rw [List.map_cons,List.flatMap_cons]
    unfold atKey at *
    rw [List.filter_append,eq,ih tail]
    by_cases e : k = a <;> simp [e,fresh]

theorem project (s : Values) (xs : List Change) (k : Nat) :
    run s xs k = run s (atKey k xs) k := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih =>
    change run (put s e) xs k = _
    by_cases h : k = e.1
    · simpa [atKey,h,run] using ih (put s e)
    · rw [run_point (put s e) s k (by simp [put,h]),ih]
      simp [atKey,h]

structure Batch where
  base : Nat
  edits : List Change
  keys : List Nat
  sorted : keys.Pairwise (· < ·)
  covered : ∀ e ∈ edits, e.1 ∈ keys

def build (b : Batch) : Generation where
  base := b.base
  keys := b.keys.map (bucket b.edits)
  asc := List.pairwise_map.mpr b.sorted

theorem stable (b : Batch) (k : Nat) :
    atKey k ((build b).keys.flatMap Bucket.rows) = atKey k b.edits := by
  have nd : b.keys.Pairwise (· ≠ ·) := b.sorted.imp (fun h => Nat.ne_of_lt h)
  rw [build]
  simp only [select b.edits k b.keys nd]
  split
  · rfl
  next h =>
    symm
    apply List.filter_eq_nil_iff.mpr
    intro e he
    have ne : k ≠ e.1 := fun eq => h (eq.symm ▸ b.covered e he)
    simp [ne]

theorem batch_run (s : Values) (b : Batch) :
    run s ((build b).keys.flatMap Bucket.rows) = run s b.edits := by
  funext k
  rw [project s _ k,stable,← project]

theorem replay (s : Values) (bs : List Batch) (low : Nat) :
    run s (((bs.map build).filter (fun v => decide (low ≤ v.base))).flatMap
      (fun v => v.keys.flatMap Bucket.rows)) =
    run s ((bs.filter (fun b => decide (low ≤ b.base))).flatMap Batch.edits) := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    have base : (build b).base = b.base := rfl
    by_cases h : low ≤ b.base
    · simp only [List.map_cons,List.filter_cons,base,h,decide_true,↓reduceIte,List.flatMap_cons]
      have app (xs ys : List Change) : run s (xs ++ ys) = run (run s xs) ys := by
        simp [run]
      rw [app,app,batch_run,ih]
    · simpa [base,h] using ih s

open HistorySweep (K)
open HistoryHolders (Probes Covered live)
open HistoryIntervals (Plan requests search)

theorem conflict {floor retained} (bs : List Batch)
    (path : HistoryRounds.Timeline floor retained (HistoryBlocks.journal (bs.map build)))
    {xs pins o a d now} (scan : HistoryPins.Scan xs pins o) (ps : Probes a xs d)
    (covered : Covered a xs) (eq : floor.val = HistoryPins.oldest o now)
    {g : K} (held : live d g) (s : Values) (t : Trace) (q : Query t)
    {ranges} (p : Plan ranges) (points : List Nat) (req : q.ranges = requests ranges points) :
    HistoryValid s (((needed g.val retained).filter
      (fun z => search p points z.lo z.hi)).map Segment.rows) t ↔
      Valid s (run s ((bs.filter (fun b => decide (g.val ≤ b.base))).flatMap Batch.edits)) t := by
  rw [HistoryBlocks.conflict path scan ps covered eq held s t q p points req,replay]

end PersistCollectionsProofKernel.HistoryBuckets
