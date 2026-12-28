import HistoryFrames

namespace PersistCollectionsProofKernel.HistoryRows
open PersistCollections.BPlusTree.Cow.Sessions (Change Values put run)
open PersistCollections.BPlusTree.Cow.Sessions.MVCC
open HistoryFooter (Bytes)
open HistoryNet (compact records)

structure Row where
  key : Nat
  old : Option String
  new : Option String

def capture (s : Values) : List Change → List Row
  | [] => []
  | e::xs => ⟨e.1,s e.1,e.2⟩ :: capture (put s e) xs

def project (k : Nat) (xs : List Row) : List Delta :=
  (xs.filter fun r => decide (k = r.key)).map fun r => some (r.old,r.new)

theorem projection (s : Values) (k : Nat) (xs : List Change) :
    project k (capture s xs) = compact (records s k xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih =>
    by_cases h : k = e.1 <;> simp [capture,project,h,compact,records] at * <;> apply ih

structure Codec where
  encode : Row → Bytes
  decode : Bytes → Option Row
  inverse : ∀ r, decode (encode r) = some r

def Fits (c : Codec) (limit : Nat) (rs : List Row) :=
  ∀ r ∈ rs, (c.encode r).length ≤ limit ∧ (c.encode r).length < 256^8

def write (c : Codec) (rs : List Row) := HistoryFrames.pack (rs.map c.encode)

def read (c : Codec) (limit : Nat) (bs : Bytes) : Option (List Row) := do
  let payloads ← HistoryFrames.parse limit bs
  payloads.mapM c.decode

theorem roundtrip (c : Codec) (limit : Nat) (rs : List Row) (fit : Fits c limit rs) :
    read c limit (write c rs) = some rs := by
  have ok := HistoryFrames.roundtrip limit (rs.map c.encode) (by
    intro b hb
    obtain ⟨r,mem,rfl⟩ := List.mem_map.mp hb
    exact fit r mem)
  simp only [read,write,ok,Option.bind_eq_bind,Option.bind_some]
  clear ok fit
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [List.mapM_cons,c.inverse,ih]

-- The input to each generation is a list of selected blocks in index
-- order. A failed frame or record decode propagates to the entire walk.
def readBatch (c : Codec) (limit : Nat) (files : List Bytes) : Option (List Row) :=
  (files.mapM (read c limit)).map List.flatten

theorem batch (c : Codec) (limit : Nat) (blocks : List (List Row))
    (fit : ∀ rs ∈ blocks, Fits c limit rs) :
    readBatch c limit (blocks.map (write c)) = some blocks.flatten := by
  have all : (blocks.map (write c)).mapM (read c limit) = some blocks := by
    induction blocks with
    | nil => rfl
    | cons rs rest ih =>
      have head := roundtrip c limit rs (fit rs (by simp))
      have tail := ih (fun x hx => fit x (by simp [hx]))
      simp [List.mapM_cons,head,tail]
  simp [readBatch,all]

def load (c : Codec) (limit : Nat) (newest : List (List Bytes)) :=
  (newest.mapM (readBatch c limit)).map List.reverse

inductive Stored (t : Trace) (c : Codec) (limit : Nat) :
    Values → List Change → List (List Bytes) → Prop where
  | nil (s) : Stored t c limit s [] []
  | step {s xs files} (edits : List Change) (blocks : List (List Row))
      (fit : ∀ rs ∈ blocks, Fits c limit rs)
      (order : ∀ k, touches t k → project k blocks.flatten = project k (capture s edits))
      (tail : Stored t c limit (run s edits) xs files) :
      Stored t c limit s (edits ++ xs) (files ++ [blocks.map (write c)])

theorem recover {t c limit s xs files} (h : Stored t c limit s xs files) :
    ∃ groups, load c limit files = some groups ∧
      ∀ k, touches t k → project k groups.flatten = project k (capture s xs) := by
  have split (a : Values) (es rest : List Change) :
      capture a (es ++ rest) = capture a es ++ capture (run a es) rest := by
    induction es generalizing a with
    | nil => rfl
    | cons e es ih => simp [capture,ih,run]
  induction h with
  | nil => exact ⟨[],rfl,fun _ _ => rfl⟩
  | @step s xs files edits blocks fit order tail ih =>
    obtain ⟨groups,ok,flat⟩ := ih
    have append (k : Nat) (a b : List Row) :
        project k (a ++ b) = project k a ++ project k b := by simp [project]
    refine ⟨blocks.flatten :: groups,?_,?_⟩
    case refine_2 =>
      intro k hk
      rw [List.flatten_cons,split,append,append,order k hk,flat k hk]
    unfold load at *
    cases e : files.mapM (readBatch c limit) with
    | none => simp [e] at ok
    | some ys =>
      simp [e] at ok
      subst groups
      simp [List.mapM_append,List.mapM_cons,e,batch c limit blocks fit]

open HistorySweep (K)
open HistoryHolders (Probes Covered live)
open HistoryBuckets (Batch build)
open HistoryBlocks (journal)
open HistoryRequests (Track plan extend)
open HistoryIntervals (search)

theorem conflict {floor retained} (bs : List Batch)
    (path : HistoryRounds.Timeline floor retained (journal (bs.map build)))
    {xs pins o a d now} (scan : HistoryPins.Scan xs pins o) (ps : Probes a xs d)
    (covered : Covered a xs) (eq : floor.val = HistoryPins.oldest o now)
    {g : K} (held : live d g) (s : Values) (t : Trace)
    {ranges points} (tr : Track t.reads ranges points)
    {c limit files} (stored : Stored t c limit s
      (((needed g.val retained).filter (fun z =>
        search (plan tr) (extend points t.edits) z.lo z.hi)).map Segment.rows).flatten files) :
    ∃ groups, load c limit files = some groups ∧
      (HistoryNet.Check (plan tr) (extend points t.edits)
        (fun k => groups.map (project k)) ↔
        Valid s (run s ((bs.filter (fun b => decide (g.val ≤ b.base))).flatMap Batch.edits)) t) := by
  obtain ⟨groups,ok,faithful⟩ := recover stored
  refine ⟨groups,ok,?_⟩
  apply HistoryRequests.conflict bs path scan ps covered eq held s t tr
  intro k hk
  rw [← projection,← faithful k hk]
  clear faithful ok
  induction groups with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons,List.flatten_cons,List.flatten_cons,ih]
    simp [project]

theorem rejected {α β : Type} (f : α → Option β) {x : α} {xs : List α}
    (inside : x ∈ xs) (bad : f x = none) : xs.mapM f = none := by
  induction xs with
  | nil => contradiction
  | cons a rest ih =>
    rcases List.mem_cons.mp inside with rfl | mem
    · simp [List.mapM_cons,bad]
    · cases h : f a <;> simp [List.mapM_cons,h,ih mem]

theorem reject_block {c limit files blocks bs}
    (generation : blocks ∈ files) (block : bs ∈ blocks)
    (bad : read c limit bs = none) : load c limit files = none := by
  have failure : readBatch c limit blocks = none := by
    simp [readBatch,rejected _ block bad]
  simp [load,rejected _ generation failure]

theorem reject_row {c limit files blocks bs payloads payload}
    (generation : blocks ∈ files) (block : bs ∈ blocks)
    (parsed : HistoryFrames.parse limit bs = some payloads)
    (row : payload ∈ payloads) (bad : Codec.decode c payload = none) :
    load c limit files = none := by
  apply reject_block generation block
  simp [read,parsed,rejected _ row bad]

end PersistCollectionsProofKernel.HistoryRows
