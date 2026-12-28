import HistoryGenerations

namespace PersistCollectionsProofKernel.HistoryBuffers
open PersistCollections.BPlusTree.Cow.Sessions (Values run Change)
open PersistCollections.BPlusTree.Cow.Sessions.MVCC
open HistoryBlocks (Bucket lt pack blocks)
open HistoryBuckets (Batch build atKey)
open HistoryRows (Codec write capture)
open HistoryGenerations (captureKey appendFrames record)
open HistoryFooter (Bytes)
open HistoryPublication (published)

def pending (c : Codec) (s : Values) (b : Batch) :=
  (capture s b.edits).foldl (record c) (fun _ => [])

def Ready (c : Codec) (s : Values) (m : Nat → Bytes) (xs : List Bucket) :=
  ∀ b ∈ xs, m b.key = write c (capture s b.rows)

theorem ready (c : Codec) (s : Values) (b : Batch) :
    Ready c s (pending c s b) (build b).keys := by
  intro x hx
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hx
  simp only [pending,appendFrames,List.nil_append,HistoryBuckets.bucket,HistoryBuckets.lookup]
  rw [captureKey s s _ _ rfl]

theorem advance {c s m x xs} (asc : (x::xs).Pairwise lt)
    (ok : Ready c s m (x::xs)) : Ready c (run s x.rows) m xs := by
  intro b hb
  rw [ok b (by simp [hb])]
  have ne : b.key ≠ x.key := Nat.ne_of_gt ((List.pairwise_cons.mp asc).1 b hb)
  have same : run s x.rows b.key = s b.key := by
    rw [HistoryBuckets.project]
    have nil : atKey b.key x.rows = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro e he
      simp [x.same e he,ne]
    rw [nil]; rfl
  have all : atKey b.key b.rows = b.rows :=
    List.filter_eq_self.mpr fun e he => decide_eq_true (b.same e he).symm
  rw [← all,← captureKey s s _ _ rfl,← captureKey s (run s x.rows) _ _ same.symm]

theorem concat {c s m xs ys} (asc : (xs ++ ys).Pairwise lt)
    (ok : Ready c s m (xs ++ ys)) :
    xs.flatMap (fun b => m b.key) = write c (capture s (xs.flatMap Bucket.rows)) ∧
    Ready c (run s (xs.flatMap Bucket.rows)) m ys := by
  have app (a : Values) (es rest : List Change) :
      capture a (es ++ rest) = capture a es ++ capture (run a es) rest := by
    induction es generalizing a with
    | nil => rfl
    | cons e es ih => simp [capture,ih,run]
  induction xs generalizing s with
  | nil => exact ⟨rfl,ok⟩
  | cons x xs ih =>
    obtain ⟨body,tail⟩ := ih (List.pairwise_cons.mp asc).2 (advance asc ok)
    constructor
    · rw [List.flatMap_cons,List.flatMap_cons,ok x (by simp),body,app]
      simp [write,HistoryFrames.pack]
    · simpa [run,List.foldl_append] using tail

def emit (m : Nat → Bytes) (xs : List Bucket) : List Bytes :=
  match xs with
  | [] => []
  | x::rest =>
    ((x::rest.take 31).flatMap (fun b => m b.key)) :: emit m (rest.drop 31)
termination_by xs.length
decreasing_by simp

def payloads (c : Codec) (s : Values) (zs : List Segment) :=
  (published s zs).map fun p => write c p.2

theorem physical (base : Nat) (c : Codec) (s : Values) (m : Nat → Bytes)
    (xs : List Bucket) (asc : xs.Pairwise lt) (ok : Ready c s m xs) :
    emit m xs = payloads c s (pack base xs asc) := by
  cases xs with
  | nil => rw [emit,pack]; rfl
  | cons x rest =>
    have cut : (x::rest.take 31) ++ rest.drop 31 = x::rest := by simp
    have sorted : ((x::rest.take 31) ++ rest.drop 31).Pairwise lt := cut.symm ▸ asc
    have prepared : Ready c s m ((x::rest.take 31) ++ rest.drop 31) := by rw [cut]; exact ok
    obtain ⟨head,tail⟩ := concat sorted prepared
    rw [emit,pack,head,physical base c _ _ _ (List.pairwise_cons.mp asc).2.drop tail]
    rfl
termination_by xs.length
decreasing_by simp_all only [List.length_drop,List.length_cons]; omega

open HistorySidecar (Index load trailer)

theorem roundtrip (c : Codec) (s : Values) (b : Batch) (idx : Index) :
    let bs := emit (pending c s b) (build b).keys
    let index := trailer HistoryTable.crc idx bs
    load HistoryTable.crc idx (bs.flatten ++ index) index.length (HistoryTable.crc index) =
      some (payloads c s (blocks (build b))) := by
  dsimp only
  rw [HistorySidecar.roundtrip,blocks,physical _ _ _ _ _ (build b).asc (ready c s b)]

open HistoryDirectory (offsets fences)

theorem sizes (c : Codec) (s : Values) (zs : List Segment)
    (nonempty : ∀ z ∈ zs, z.rows ≠ []) :
    (payloads c s zs).length = zs.length ∧ ∀ p ∈ payloads c s zs, 8 ≤ p.length := by
  induction zs generalizing s with
  | nil => simp [payloads,published]
  | cons z zs ih =>
    obtain ⟨len,size⟩ := ih (run s z.rows) (fun x hx => nonempty x (by simp [hx]))
    have populated : capture s z.rows ≠ [] := by
      have h := nonempty z (by simp)
      cases eq : z.rows with
      | nil => contradiction
      | cons => simp [capture]
    change (write c (capture s z.rows) :: payloads c (run s z.rows) zs).length = _ ∧
      ∀ p ∈ write c (capture s z.rows) :: payloads c (run s z.rows) zs, _
    refine ⟨by simp [len],?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | mem
    · exact HistoryDirectory.minimum c _ populated
    · exact size p mem

theorem validated (c : Codec) (s : Values) (b : Batch)
    (origin : ∀ k ∈ b.keys, ∃ e ∈ b.edits, e.1 = k)
    (fit : (emit (pending c s b) (build b).keys).flatten.length < 2^64) :
    let bs := emit (pending c s b) (build b).keys
    bs.length = (blocks (build b)).length ∧
    offsets bs.flatten.length 0 (HistorySidecar.directory HistoryTable.crc 0 bs) = true ∧
    fences none (blocks (build b)) = true := by
  intro bs
  have same : bs = payloads c s (blocks (build b)) :=
    physical _ _ _ _ _ (build b).asc (ready c s b)
  obtain ⟨len,size⟩ := sizes c s _ (HistoryDirectory.nonempty b origin)
  rw [← same] at len size
  obtain ⟨_,valid,sep⟩ := HistoryBlocks.layout (build b).base (build b).keys (build b).asc
  refine ⟨len,?_,(HistoryDirectory.ordered none _).mpr ⟨fun z hz => ⟨(valid z hz).2.1,by simp⟩,sep⟩⟩
  simpa only [Nat.zero_add] using HistoryDirectory.accepts HistoryTable.crc bs 0 size
    (by rw [Nat.zero_add]; exact fit)

end PersistCollectionsProofKernel.HistoryBuffers
