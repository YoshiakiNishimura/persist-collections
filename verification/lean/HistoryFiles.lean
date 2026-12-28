import HistoryVisit
import HistoryTable
import HistoryCursor

namespace PersistCollectionsProofKernel.HistoryFiles
open PersistCollections.BPlusTree.Cow.Sessions.MVCC
open HistoryFooter (Bytes)
open HistorySidecar (Entry)

structure File where
  data : Bytes
  indexLen : Nat
  expected : HistoryWords.Small

structure Source where
  lookup : Nat → Option File
  decode : Bytes → Option (Nat × List (Entry × Segment))
  bridge : Nat → Bool

def blocks (src : Source) (keep : Segment → Bool) (g : Nat) : Option (List Bytes) := do
  let file ← src.lookup g
  if file.indexLen > file.data.length then return ← none
  let start := file.data.length - file.indexLen
  let index := file.data.drop start
  if HistoryTable.crc index ≠ file.expected then return ← none
  let (id,entries) ← src.decode index
  if id ≠ g || (src.bridge g && !entries.isEmpty) then return ← none
  if !(HistoryDirectory.offsets start 0 (entries.map Prod.fst) &&
       HistoryDirectory.fences none (entries.map Prod.snd)) then return ← none
  let chosen := (entries.filter (fun e => keep e.2)).map Prod.fst
  HistoryCursor.scan HistoryTable.crc file.data start ⟨file.data.length,none⟩ chosen

def collect (src : Source) (keep : Segment → Bool) (ns : List Nat) :=
  ns.mapM (blocks src keep)

theorem missing {src keep ns g} (mem : g ∈ ns) (absent : Source.lookup src g = none) :
    collect src keep ns = none := by
  exact HistoryRows.rejected _ mem (by simp [blocks,absent])

theorem paired {src keep ns files} (ok : collect src keep ns = some files) :
    List.Forall₂ (fun n file => blocks src keep n = some file) ns files := by
  unfold collect at ok
  induction ns generalizing files with
  | nil => simp at ok; subst files; exact .nil
  | cons n ns ih =>
    cases h : blocks src keep n with
    | none => simp [List.mapM_cons,h] at ok
    | some group =>
      cases e : ns.mapM (blocks src keep) with
      | none => simp [List.mapM_cons,h,e] at ok
      | some tail =>
        simp [List.mapM_cons,h,e] at ok
        subst files
        exact .cons h (ih e)

theorem identified {src keep g payload} (ok : blocks src keep g = some payload) :
    ∃ file entries, src.lookup g = some file ∧
      src.decode (file.data.drop (file.data.length - file.indexLen)) = some (g,entries) ∧
      (src.bridge g = true → entries = [] ∧ payload = []) := by
  cases h : src.lookup g with
  | none => simp [blocks,h] at ok
  | some f =>
    by_cases short : f.indexLen > f.data.length
    · simp [blocks,h,short] at ok
    let index := f.data.drop (f.data.length - f.indexLen)
    simp [blocks,h,short] at ok
    replace ok := ok.2
    cases dec : src.decode index with
    | none => unfold index at dec; simp [dec] at ok
    | some pair =>
      obtain ⟨id,entries⟩ := pair
      unfold index at dec
      simp [dec] at ok
      by_cases mismatch : id ≠ g
      · simp [mismatch] at ok
      have same := not_not.mp mismatch
      subst id
      refine ⟨f,entries,rfl,dec,?_⟩
      intro bridge
      cases entries with
      | nil => simp [bridge,HistoryCursor.scan] at ok; simp_all
      | cons => simp [bridge] at ok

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
    {get x last ns} (done : HistoryLinks.walk get g x = some (last,ns))
    (src : Source) (loaded : collect src (fun z =>
      search (plan tr) (extend points t.edits) z.lo z.hi) ns = some files) :
    HistoryVisit.accepted (fun k => search (plan tr) (extend points t.edits) k k)
      g.val ns outputs ↔
      Valid s (run s ((bs.filter (fun b => decide (g.val ≤ b.base))).flatMap Batch.edits)) t :=
  HistoryVisit.conflict bs path scan ps covered eq held s t tr stored decoded ok
    done (paired loaded).length_eq

end PersistCollectionsProofKernel.HistoryFiles
