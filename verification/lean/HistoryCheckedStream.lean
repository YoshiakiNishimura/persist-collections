import HistoryDirectory
import HistoryStream

namespace PersistCollectionsProofKernel.HistoryCheckedStream
open PersistCollections.BPlusTree.Cow.Sessions.MVCC
open HistoryRows (Row)
open HistoryStream (Emit Blocks)

-- Selected block records are checked in forward decode order.
structure Checked where
  entry : Segment
  first : Row
  rest : List Row
  low : first.key = entry.lo
  high : ((first::rest).getLast (by simp)).key = entry.hi
  order : (first::rest).Pairwise (fun x y => x.key ≤ y.key)

def rows (b : Checked) := b.first :: b.rest

theorem inside (b : Checked) (r : Row) (mem : r ∈ rows b) :
    b.entry.lo ≤ r.key ∧ r.key ≤ b.entry.hi := by
  rw [← b.low,← b.high]
  have bound (a : Row) (rs : List Row)
      (asc : (a::rs).Pairwise (fun x y => x.key ≤ y.key))
      (h : r ∈ a::rs) : r.key ≤ ((a::rs).getLast (by simp)).key := by
    clear mem
    induction rs generalizing a r with
    | nil => simp at h; subst r; exact Nat.le_refl _
    | cons x xs ih =>
      obtain ⟨lo,tail⟩ := List.pairwise_cons.mp asc
      rcases List.mem_cons.mp h with rfl | m
      · exact (lo x (by simp)).trans (ih x x tail (by simp))
      · exact ih r x tail m
  refine ⟨?_,bound b.first b.rest b.order mem⟩
  rcases List.mem_cons.mp mem with rfl | h
  · exact Nat.le_refl _
  · exact (List.pairwise_cons.mp b.order).1 r h

theorem emit (bs : List Checked)
    (sorted : bs.Pairwise (fun a b => a.entry.hi < b.entry.lo)) :
    ∃ out, Blocks (bs.flatMap rows) out := by
  induction bs with
  | nil => exact ⟨[],.empty⟩
  | cons b bs ih =>
    obtain ⟨lt,tail⟩ := List.pairwise_cons.mp sorted
    obtain ⟨out,h⟩ := ih tail
    obtain ⟨front,one⟩ := HistoryStream.total b.first b.rest b.order
    refine ⟨front ++ out,Blocks.more one ?_ h⟩
    intro x hx y hy
    obtain ⟨c,hc,mem⟩ := List.mem_flatMap.mp hy
    exact Nat.lt_of_le_of_lt (inside b x hx).2
      (Nat.lt_of_lt_of_le (lt c hc) (inside c y mem).1)

structure Generation where
  directory : List Segment
  valid : HistoryDirectory.fences none directory = true
  selected : List Checked
  subsequence : (selected.map Checked.entry).Sublist directory

def decoded (g : Generation) := g.selected.flatMap rows

theorem validated (gs : List Generation) :
    ∃ outputs, List.Forall₂ Blocks (gs.map decoded) outputs := by
  induction gs with
  | nil => exact ⟨[],.nil⟩
  | cons g gs ih =>
    have sorted := ((HistoryDirectory.ordered none _).mp g.valid).2
    have selected := sorted.sublist g.subsequence
    obtain ⟨out,ok⟩ := emit g.selected (List.pairwise_map.mp selected)
    obtain ⟨rest,tail⟩ := ih
    exact ⟨out::rest,.cons ok tail⟩

open HistoryStream (stream)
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
    (gs : List Generation) (loaded : HistoryRows.load c limit files = some (gs.map decoded))
    : ∃ outputs, List.Forall₂ Blocks (gs.map decoded) outputs ∧
    ((∀ k, unchanged (if search (plan tr) (extend points t.edits) k k
        then stream k outputs else none)) ↔
      Valid s (run s ((bs.filter (fun b => decide (g.val ≤ b.base))).flatMap Batch.edits)) t) := by
  obtain ⟨outputs,ok⟩ := validated gs
  exact ⟨outputs,ok,HistoryStream.conflict bs path scan ps covered eq held s t tr stored loaded ok⟩

end PersistCollectionsProofKernel.HistoryCheckedStream
