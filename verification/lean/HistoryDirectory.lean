import HistorySidecar

namespace PersistCollectionsProofKernel.HistoryDirectory
open HistoryFooter (Bytes)
open HistorySidecar (Entry Checksum directory)
open HistoryRows (Codec Row write)
open PersistCollections.BPlusTree.Cow.Sessions.MVCC (Segment)

-- Parallel lists stand for the offset and fence fields of the same entries.
def offsets (indexAt pos : Nat) : List Entry → Bool
  | [] => decide (pos = indexAt)
  | e::es => decide (e.offset = pos ∧ 8 ≤ e.len ∧ pos + e.len < 2^64) &&
      offsets indexAt (pos + e.len) es

theorem positions (indexAt pos : Nat) (es : List Entry) :
    offsets indexAt pos es = true ↔
    pos + (es.map Entry.len).sum = indexAt ∧
    ∀ i : Nat, ∀ e, es[i]? = some e →
      e.offset = pos + ((es.take i).map Entry.len).sum ∧
      8 ≤ e.len ∧ e.offset + e.len < 2^64 := by
  induction es generalizing pos with
  | nil => simp [offsets]
  | cons e es ih =>
    simp only [offsets,Bool.and_eq_true,decide_eq_true_eq,ih,List.map_cons,List.sum_cons]
    constructor
    · rintro ⟨⟨eq,size,fit⟩,endEq,rest⟩
      refine ⟨by omega,?_⟩
      intro i x hx
      cases i with
      | zero => simp at hx; subst x; simp [eq,size]; exact fit
      | succ i => simpa [Nat.add_assoc] using rest i x (by simpa using hx)
    · rintro ⟨endEq,all⟩
      have first := all 0 e (by simp)
      simp at first
      refine ⟨by omega,by omega,?_⟩
      intro i x hx
      simpa [Nat.add_assoc] using all (i+1) x (by simpa using hx)

theorem accepts (crc : Checksum) (bs : List Bytes) (pos : Nat)
    (size : ∀ b ∈ bs, 8 ≤ b.length) (fit : pos + bs.flatten.length < 2^64) :
    offsets (pos + bs.flatten.length) pos (directory crc pos bs) = true := by
  induction bs generalizing pos with
  | nil => simp [directory,offsets]
  | cons b bs ih =>
    rw [List.flatten_cons,List.length_append,← Nat.add_assoc] at fit ⊢
    rw [directory,offsets,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨rfl,size b (by simp),by change pos + b.length < 2^64; omega⟩,ih _ (fun x hx => size x (by simp [hx])) fit⟩

def fences (last : Option Nat) : List Segment → Bool
  | [] => true
  | z::zs => decide (z.lo ≤ z.hi ∧ ∀ x ∈ last, x < z.lo) && fences (some z.hi) zs

theorem ordered (last : Option Nat) (zs : List Segment) :
    fences last zs = true ↔
      (∀ z ∈ zs, z.lo ≤ z.hi ∧ ∀ x ∈ last, x < z.lo) ∧
      zs.Pairwise (fun a b => a.hi < b.lo) := by
  induction zs generalizing last with
  | nil => simp [fences]
  | cons z zs ih =>
    simp only [fences,Bool.and_eq_true,decide_eq_true_eq,ih,List.pairwise_cons,
      List.forall_mem_cons,Option.mem_some_iff]
    constructor
    · rintro ⟨⟨ok,prev⟩,rest,sep⟩
      refine ⟨⟨⟨ok,prev⟩,?_⟩,?_,sep⟩
      · intro y hy
        have h := rest y hy
        exact ⟨h.1,fun x hx => Nat.lt_trans (prev x hx)
          (Nat.lt_of_le_of_lt ok (h.2 _ rfl))⟩
      · exact fun y hy => (rest y hy).2 _ rfl
    · rintro ⟨⟨head,rest⟩,low,sep⟩
      exact ⟨head,fun y hy => ⟨(rest y hy).1,fun x hx => hx.symm ▸ low y hy⟩,sep⟩

theorem minimum (c : Codec) (rs : List Row) (ne : rs ≠ []) :
    8 ≤ (write c rs).length := by
  cases rs with
  | nil => contradiction
  | cons r rest =>
    simp [write,HistoryFrames.pack,HistoryFrames.frame,HistoryWords.width]

open HistoryBlocks (Bucket pack lt)

theorem generated (crc : Checksum) (c : Codec) (base : Nat)
    (keys : List Bucket) (asc : keys.Pairwise lt)
    (rows : Segment → List Row)
    (nonempty : ∀ z ∈ pack base keys asc, rows z ≠ [])
    (fit : ((pack base keys asc).map (fun z => write c (rows z))).flatten.length < 2^64) :
    let zs := pack base keys asc
    let bs := zs.map (fun z => write c (rows z))
    offsets bs.flatten.length 0 (directory crc 0 bs) = true ∧ fences none zs = true := by
  intro zs bs
  obtain ⟨_,valid,sep⟩ := HistoryBlocks.layout base keys asc
  have size : ∀ b ∈ bs, 8 ≤ b.length := by
    intro b mem
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
    exact minimum c _ (nonempty z hz)
  constructor
  · simpa only [Nat.zero_add] using accepts crc bs 0 size (by rw [Nat.zero_add]; exact fit)
  · exact (ordered none zs).mpr ⟨fun z hz => ⟨(valid z hz).2.1,by simp⟩,sep⟩

open HistoryBuckets (Batch build bucket)
open HistoryBlocks (blocks)
open HistoryRows (capture)
open PersistCollections.BPlusTree.Cow.Sessions (Values Change)

theorem populated (base : Nat) (xs : List Bucket) (asc : xs.Pairwise lt)
    (present : ∀ x ∈ xs, x.rows ≠ []) :
    ∀ z ∈ pack base xs asc, z.rows ≠ [] := by
  cases xs with
  | nil => simp [pack]
  | cons a rest =>
    rw [pack]
    intro z hz
    rcases List.mem_cons.mp hz with eq | mem
    · subst z
      simp [HistoryBlocks.block,present a (by simp)]
    · exact populated base (rest.drop 31) (List.pairwise_cons.mp asc).2.drop
        (fun x hx => present x (List.mem_cons_of_mem _ (List.mem_of_mem_drop hx))) z mem
termination_by xs.length
decreasing_by simp_wf; simp_all

theorem nonempty (b : Batch) (origin : ∀ k ∈ b.keys, ∃ e ∈ b.edits, e.1 = k) :
    ∀ z ∈ blocks (build b), z.rows ≠ [] := by
  apply populated
  intro x hx
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hx
  obtain ⟨e,he,eq⟩ := origin k hk
  have mem : e ∈ (bucket b.edits k).rows := by
    simp [bucket,HistoryBuckets.lookup,HistoryBuckets.atKey,he,eq]
  exact List.ne_nil_of_mem mem

theorem keys (s : Values) (xs : List Change) :
    (capture s xs).map Row.key = xs.map Prod.fst := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih => simp [capture,ih]

theorem records (b : Batch) (origin : ∀ k ∈ b.keys, ∃ e ∈ b.edits, e.1 = k)
    (z : Segment) (mem : z ∈ blocks (build b)) (s : Values) :
    capture s z.rows ≠ [] ∧ ∀ r ∈ capture s z.rows, z.lo ≤ r.key ∧ r.key ≤ z.hi := by
  constructor
  · have h := nonempty b origin z mem
    cases hr : z.rows with
    | nil => contradiction
    | cons => simp [capture]
  · intro r hr
    have inside : r.key ∈ (capture s z.rows).map Row.key := List.mem_map_of_mem hr
    rw [keys] at inside
    obtain ⟨e,he,eq⟩ := List.mem_map.mp inside
    rw [← eq]
    exact z.covers e he

theorem decoded (b : Batch) (origin : ∀ k ∈ b.keys, ∃ e ∈ b.edits, e.1 = k)
    (z : Segment) (mem : z ∈ blocks (build b)) (s : Values) (c : Codec) (limit : Nat)
    (fit : HistoryRows.Fits c limit (capture s z.rows)) :
    let bytes := write c (capture s z.rows)
    8 ≤ bytes.length ∧ ∃ rows, HistoryRows.read c limit bytes = some rows ∧
      ∀ r ∈ rows, z.lo ≤ r.key ∧ r.key ≤ z.hi := by
  obtain ⟨ne,valid⟩ := records b origin z mem s
  exact ⟨minimum c _ ne,_,HistoryRows.roundtrip c limit _ fit,valid⟩

end PersistCollectionsProofKernel.HistoryDirectory
