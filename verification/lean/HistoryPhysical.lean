import HistoryCheckedStream
import HistoryFiles
import HistoryWords

namespace PersistCollectionsProofKernel.HistoryPhysical
open PersistCollections.BPlusTree.Cow.Sessions.MVCC
open HistoryFooter (Bytes)
open HistoryHeader (Header)
open HistoryLinks (Node ValidLink walk)
open HistorySweep (K)

structure Disk where
  arena : Nat → Bytes
  delta : Nat → Option Bytes
  decode : Bytes → Option (Nat × List (HistorySidecar.Entry × Segment))

def header (disk : Disk) (x : Node) :=
  (HistoryWords.parse HistoryTable.crc (disk.arena x.arena.val) x.address.val).map
    (HistoryHeader.unpack HistoryWords.fields)

def source (disk : Disk) (x : Node) (h : Header) : HistoryFiles.Source where
  lookup n := (disk.delta n).map fun bs => ⟨bs,h.indexLen.val,h.indexCRC⟩
  decode := disk.decode
  bridge _ := decide (h.prev.arena ≠ x.arena)

inductive Visit (d : Disk) (keep : Segment → Bool) (stop : K) :
    Node → Node → List Nat → List (List Bytes) → Prop where
  | done (x : Node) (eq : x.generation.val = stop.val) : Visit d keep stop x x [] []
  | step {x last ns files payload} (h : Header) (got : header d x = some h)
      (link : ValidLink stop x h.prev)
      (loaded : HistoryFiles.blocks (source d x h) keep h.prev.generation.val = some payload)
      (tail : Visit d keep stop h.prev last ns files) :
      Visit d keep stop x last (h.prev.generation.val::ns) (payload::files)

theorem fetch {d x h} (got : header d x = some h) :
    HistoryWords.fetch HistoryTable.crc d.arena x = some h.prev := by
  unfold header at got
  obtain ⟨bs,ok,rfl⟩ := Option.map_eq_some_iff.mp got
  rw [HistoryWords.fetch,ok]
  rfl

theorem refineWalk {d keep stop x last ns files} (v : Visit d keep stop x last ns files) :
    walk (HistoryWords.fetch HistoryTable.crc d.arena) stop x = some (last,ns) ∧
      ns.length = files.length := by
  induction v with
  | done x eq => rw [walk]; simp [eq]
  | step h got link loaded tail ih =>
    have high := Nat.lt_of_le_of_lt link.2.1 link.2.2.1
    constructor
    · rw [walk, ite_eq_right (Nat.not_lt.mpr high.le), ite_eq_right (Nat.ne_of_gt high), fetch got]
      simp [link,ih.1]
    · simp [ih.2]

theorem identified {d x h keep payload}
    (loaded : HistoryFiles.blocks (source d x h) keep h.prev.generation.val = some payload) :
    ∃ data entries, d.delta h.prev.generation.val = some data ∧
      d.decode (data.drop (data.length - h.indexLen.val)) = some (h.prev.generation.val,entries) ∧
      (h.prev.arena ≠ x.arena → entries = [] ∧ payload = []) := by
  obtain ⟨file,entries,found,decoded,bridge⟩ := HistoryFiles.identified loaded
  unfold source at found
  obtain ⟨data,ok,rfl⟩ := Option.map_eq_some_iff.mp found
  exact ⟨data,entries,ok,decoded,fun ne => bridge (decide_eq_true ne)⟩

theorem exactPath {d keep pin root bs files last ns}
    (placed : HistoryFooter.Placed (HistoryHeader.layout HistoryWords.fields
      (HistoryWords.format HistoryTable.crc) d.arena) pin root bs)
    (v : Visit d keep pin.generation root last ns files) :
    last = pin ∧ ns = (HistoryChain.bases bs pin).reverse ∧ files.length = (HistoryChain.bases bs pin).length := by
  obtain ⟨walked,len⟩ := refineWalk v
  rw [HistoryWords.walk placed] at walked
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj walked.symm)
  simp only [List.length_reverse] at len
  exact ⟨rfl,rfl,len.symm⟩

open HistoryStream (Blocks)
open PersistCollections.BPlusTree.Cow.Sessions (Values run)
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
    {c limit files} (stored : HistoryRows.Stored t c limit s
      (((needed g.val retained).filter (fun z =>
        search (plan tr) (extend points t.edits) z.lo z.hi)).map Segment.rows).flatten files)
    {inputs outputs} (decoded : HistoryRows.load c limit files = some inputs)
    (ok : List.Forall₂ Blocks inputs outputs)
    {disk x last ns} (v : Visit disk (fun z =>
      search (plan tr) (extend points t.edits) z.lo z.hi) g x last ns files) :
    HistoryVisit.accepted (fun k => search (plan tr) (extend points t.edits) k k)
      g.val ns outputs ↔
      Valid s (run s ((bs.filter (fun b => decide (g.val ≤ b.base))).flatMap Batch.edits)) t :=
  HistoryVisit.conflict bs path scan ps covered eq held s t tr stored decoded ok
    (refineWalk v).1 (refineWalk v).2

open HistoryCheckedStream (Generation rows decoded validated)
open HistoryRows (Codec Fits write load readBatch)

def encoded (c : Codec) (g : Generation) := (g.selected.map rows).map (write c)

theorem checkedLoad (c : Codec) (limit : Nat) (gs : List Generation)
    (fit : ∀ g ∈ gs, ∀ rs ∈ g.selected.map rows, Fits c limit rs) :
    load c limit (gs.map (encoded c)) = some (gs.reverse.map decoded) := by
  have forward : (gs.map (encoded c)).mapM (readBatch c limit) = some (gs.map decoded) := by
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      have one : readBatch c limit (encoded c g) = some (decoded g) := by
        simpa [encoded,decoded,List.flatMap_def] using
          HistoryRows.batch c limit (g.selected.map rows) (fit g (by simp))
      simp [List.mapM_cons,one,ih (fun x hx => fit x (by simp [hx]))]
  simp [load,forward,List.map_reverse]

theorem checkedConflict {floor retained} (bs : List Batch)
    (path : HistoryRounds.Timeline floor retained (journal (bs.map build)))
    {xs pins o a d now} (scan : HistoryPins.Scan xs pins o) (ps : Probes a xs d)
    (covered : Covered a xs) (eq : floor.val = HistoryPins.oldest o now)
    {g : K} (held : live d g) (s : Values) (t : Trace)
    {ranges points} (tr : Track t.reads ranges points)
    {c limit files} (stored : HistoryRows.Stored t c limit s
      (((needed g.val retained).filter (fun z =>
        search (plan tr) (extend points t.edits) z.lo z.hi)).map Segment.rows).flatten files)
    (gs : List Generation) (layout : files = gs.map (encoded c))
    (fit : ∀ gen ∈ gs, ∀ rs ∈ gen.selected.map rows, Fits c limit rs)
    {disk x last ns} (v : Visit disk (fun z =>
      search (plan tr) (extend points t.edits) z.lo z.hi) g x last ns files) :
    ∃ outputs, List.Forall₂ Blocks (gs.reverse.map decoded) outputs ∧
    (HistoryVisit.accepted (fun k => search (plan tr) (extend points t.edits) k k)
      g.val ns outputs ↔
      Valid s (run s ((bs.filter (fun b => decide (g.val ≤ b.base))).flatMap Batch.edits)) t) := by
  subst files
  obtain ⟨outputs,ok⟩ := validated gs.reverse
  exact ⟨outputs,ok,conflict bs path scan ps covered eq held s t tr stored
    (checkedLoad c limit gs fit) ok v⟩

end PersistCollectionsProofKernel.HistoryPhysical
