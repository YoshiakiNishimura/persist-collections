import HistoryRequests

namespace PersistCollectionsProofKernel.HistoryFidelity
open PersistCollections.BPlusTree.Cow.Sessions (Change Values put run)
open PersistCollections.BPlusTree.Cow.Sessions.MVCC
open HistoryBuckets (Batch build atKey)
open HistoryNet (records compact)
open HistoryIntervals (Plan requests search hit)
open HistoryBlocks (journal)

def pairs (old : Option String) : List Change → List Delta
  | [] => []
  | e::xs => some (old,e.2) :: pairs e.2 xs

theorem project (s : Values) (k : Nat) (xs : List Change) :
    compact (records s k xs) = pairs (s k) (atKey k xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih =>
    have tail := ih (put s e)
    by_cases h : k = e.1 <;>
      simp [compact,records,atKey,pairs,put,h] at tail ⊢ <;> exact tail

theorem selected {ranges} (p : Plan ranges) (points : List Nat)
    (k : Nat) (touch : hit (requests ranges points) k k) (log : List Segment) :
    atKey k ((log.filter (fun z => search p points z.lo z.hi)).flatMap Segment.rows) =
    atKey k (log.flatMap Segment.rows) := by
  induction log with
  | nil => rfl
  | cons z zs ih =>
    have keep : ∀ e ∈ z.rows, k = e.1 → search p points z.lo z.hi = true := by
      intro e he eq
      obtain ⟨l,u⟩ := z.covers e he
      obtain ⟨r,m,a,b⟩ := touch
      exact (HistoryIntervals.search_spec p points (l.trans u)).mpr ⟨r,m,by omega,by omega⟩
    unfold atKey at *
    cases h : search p points z.lo z.hi with
    | true => simp [h,ih]
    | false =>
      have absent : z.rows.filter (fun e => decide (k = e.1)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro e he
        simp [show k ≠ e.1 from fun eq => by simpa [h] using keep e he eq]
      simp [h,absent,ih]

theorem stable (bs : List Batch) (low k : Nat) :
    atKey k ((needed low (journal (bs.map build))).flatMap Segment.rows) =
    atKey k ((bs.filter (fun b => decide (low ≤ b.base))).flatMap Batch.edits) := by
  rw [HistoryBlocks.replay]
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have base : (build b).base = b.base := rfl
    have same := HistoryBuckets.stable b k
    unfold atKey at *
    by_cases h : low ≤ b.base <;> simp [base,h,same,ih]

-- One logical stream per key, newest generation first on the read path.
-- A codec includes the framing of one generation's selected records.
structure Codec (Bytes : Type) where
  encode : List Delta → Bytes
  decode : Bytes → List Delta
  roundtrip : ∀ xs, decode (encode xs) = xs

def write {Bytes} (c : Codec Bytes) (s : Values) (k : Nat) : List Batch → List Bytes
  | [] => []
  | b::bs => c.encode (compact (records s k b.edits)) :: write c (run s b.edits) k bs

def read {Bytes} (c : Codec Bytes) (newest : List Bytes) :=
  (newest.map c.decode).reverse

theorem roundtrip {Bytes} (c : Codec Bytes) (s : Values) (k : Nat) (bs : List Batch) :
    (read c (write c s k bs).reverse).flatten =
    compact (records s k (bs.flatMap Batch.edits)) := by
  simp only [read,List.map_reverse,List.reverse_reverse]
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    rw [write,List.map_cons,c.roundtrip,List.flatten_cons,ih,List.flatMap_cons,
      HistoryNet.split_records]
    simp [compact]

open HistorySweep (K)
open HistoryHolders (Probes Covered live)
open HistoryRequests (Track plan extend)

theorem conflict {floor retained} (bs : List Batch)
    (path : HistoryRounds.Timeline floor retained (journal (bs.map build)))
    {xs pins o a d now} (scan : HistoryPins.Scan xs pins o) (ps : Probes a xs d)
    (covered : Covered a xs) (eq : floor.val = HistoryPins.oldest o now)
    {g : K} (held : live d g) (s : Values) (t : Trace)
    {ranges points} (tr : Track t.reads ranges points)
    {Bytes} (c : Codec Bytes) (disk : Nat → List Bytes)
    (order : ∀ k, touches t k → disk k =
      (write c s k (bs.filter (fun b => decide (g.val ≤ b.base)))).reverse) :
    HistoryNet.Check (plan tr) (extend points t.edits) (fun k => read c (disk k)) ↔
      Valid s (run s ((bs.filter (fun b => decide (g.val ≤ b.base))).flatMap Batch.edits)) t := by
  apply HistoryRequests.conflict bs path scan ps covered eq held s t tr
  intro k hk
  have le : floor.val ≤ g.val := by
    rw [eq,HistoryPins.low scan]
    exact watermark_le _ _ _ ((HistoryPins.membership scan g).mpr
      (HistoryHolders.survivor ps covered held))
  have same : needed g.val retained = needed g.val (journal (bs.map build)) := by
    rw [← HistoryRounds.later _ _ le retained,HistoryRounds.replay path,
      HistoryRounds.later _ _ le _]
  rw [order k hk,roundtrip,project,project,← List.flatMap_def,
    selected _ _ k ((HistoryRequests.exact_keys tr k).mpr hk),same,stable]

open HistoryLinks (Node)

theorem order_of_walk {get : Node → Option Node} {stop : K} {root last chain}
    (done : HistoryLinks.walk get stop root = some (last,chain))
    (bs : List Batch) (asc : (bs.map Batch.base).Pairwise (· < ·))
    (members : ∀ n, n ∈ chain ↔ n ∈ bs.map Batch.base) :
    chain = (bs.map Batch.base).reverse := by
  have desc := (HistoryLinks.walk_spec get stop root last chain done).2.1
  have rev : (bs.map Batch.base).reverse.Pairwise (· > ·) :=
    List.pairwise_reverse.mpr asc
  have nd : chain.Pairwise (· ≠ ·) := desc.imp (fun h => Nat.ne_of_gt h)
  have nr : (bs.map Batch.base).reverse.Pairwise (· ≠ ·) :=
    rev.imp (fun h => Nat.ne_of_gt h)
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ a b => False.elim (Nat.lt_asymm a b)) desc rev
  exact List.perm_ext_iff_of_nodup nd nr |>.mpr (by simpa using members)

-- Only selected keys' payloads must agree at each published base.
def Stored {Bytes} (c : Codec Bytes) (file : Nat → Nat → Bytes) (k : Nat)
    (s : Values) : List Batch → Prop
  | [] => True
  | b::bs => file b.base k = c.encode (compact (records s k b.edits)) ∧
      Stored c file k (run s b.edits) bs

theorem stream {Bytes} {c : Codec Bytes} {file : Nat → Nat → Bytes} {k s bs}
    (stored : Stored c file k s bs) :
    (bs.map Batch.base).map (fun n => file n k) = write c s k bs := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    rw [Stored] at stored
    rw [List.map_cons,List.map_cons,stored.1,ih stored.2,write]

theorem walked_conflict {floor retained} (bs : List Batch)
    (path : HistoryRounds.Timeline floor retained (journal (bs.map build)))
    {xs pins o a d now} (scan : HistoryPins.Scan xs pins o) (ps : Probes a xs d)
    (covered : Covered a xs) (eq : floor.val = HistoryPins.oldest o now)
    {g : K} (held : live d g) (s : Values) (t : Trace)
    {ranges points} (tr : Track t.reads ranges points)
    {Bytes} (c : Codec Bytes) (file : Nat → Nat → Bytes)
    {get : Node → Option Node} {root last chain}
    (done : HistoryLinks.walk get g root = some (last,chain))
    (asc : (bs.map Batch.base).Pairwise (· < ·))
    (members : ∀ n, n ∈ chain ↔ n ∈ bs.map Batch.base ∧ g.val ≤ n)
    (stored : ∀ k, touches t k → Stored c file k s
      (bs.filter (fun b => decide (g.val ≤ b.base)))) :
    HistoryNet.Check (plan tr) (extend points t.edits)
      (fun k => read c (chain.map fun n => file n k)) ↔
      Valid s (run s ((bs.filter (fun b => decide (g.val ≤ b.base))).flatMap Batch.edits)) t := by
  apply conflict bs path scan ps covered eq held s t tr c
  intro k hk
  have filt : (bs.filter (fun b => decide (g.val ≤ b.base))).map Batch.base =
      (bs.map Batch.base).filter (fun n => decide (g.val ≤ n)) := by
    rw [List.filter_map]; rfl
  have order := order_of_walk done (bs.filter (fun b => decide (g.val ≤ b.base)))
    (by rw [filt]; exact asc.filter _) (by rw [filt]; simpa using members)
  rw [order,List.map_reverse,stream (stored k hk)]

end PersistCollectionsProofKernel.HistoryFidelity
