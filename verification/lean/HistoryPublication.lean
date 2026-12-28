import HistoryPhysical

namespace PersistCollectionsProofKernel.HistoryPublication
open PersistCollections.BPlusTree.Cow.Sessions (Change Values run put)
open PersistCollections.BPlusTree.Cow.Sessions.MVCC
open HistoryRows (Row capture Stored Fits Codec)
open HistoryCheckedStream (Checked Generation rows decoded)
open HistoryPhysical (encoded Visit)
open HistoryStream (Blocks)
open HistorySweep (K)

def edit (r : Row) : Change := (r.key,r.new)

def consistent (t : Trace) (s : Values) : List Row → Prop
  | [] => True
  | r::rs => (touches t r.key → r.old = s r.key) ∧ consistent t (put s (edit r)) rs

theorem reconstruct {t s rs} (ok : consistent t s rs) {k} (hk : touches t k) :
    HistoryRows.project k rs = HistoryRows.project k (capture s (rs.map edit)) := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨old,tail⟩ := ok
    rw [List.map_cons,capture]
    have rest := ih tail
    unfold HistoryRows.project at *
    by_cases eq : k = r.key
    · subst k
      simp [edit,old hk] at rest ⊢
      exact rest
    · simp [edit,eq] at rest ⊢
      exact rest

def entries (gs : List Generation) := gs.flatMap (fun g => g.selected.map Checked.entry)

def matchesEntry (b : Checked) := (rows b).map edit = b.entry.rows

theorem changes (gs : List Generation)
    (aligned : ∀ g ∈ gs, ∀ b ∈ g.selected, matchesEntry b) :
    ((gs.flatMap decoded).map edit) = ((entries gs).map Segment.rows).flatten := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have head : (decoded g).map edit = ((g.selected.map Checked.entry).map Segment.rows).flatten := by
      rw [decoded,List.map_flatMap,List.map_map,← List.flatMap_def]
      exact List.flatMap_congr (fun b mem => aligned g (by simp) b mem)
    simp only [List.flatMap_cons,List.map_append,head,ih (fun x hx => aligned x (by simp [hx]))]
    simp [entries]

theorem split (t : Trace) (s : Values) (xs ys : List Row) :
    consistent t s (xs ++ ys) ↔ consistent t s xs ∧ consistent t (run s (xs.map edit)) ys := by
  induction xs generalizing s with
  | nil => simp [consistent,run]
  | cons r xs ih => simp [consistent,run,ih,and_assoc]

theorem stored (t : Trace) (c : Codec) (limit : Nat) (gs : List Generation) (s : Values)
    (fit : ∀ g ∈ gs, ∀ rs ∈ g.selected.map rows, Fits c limit rs)
    (ok : consistent t s (gs.flatMap decoded)) :
    Stored t c limit s ((gs.flatMap decoded).map edit) (gs.reverse.map (encoded c)) := by
  induction gs generalizing s with
  | nil => exact .nil s
  | cons g gs ih =>
    rw [List.flatMap_cons,split] at ok
    rw [List.flatMap_cons,List.map_append,List.reverse_cons,List.map_append]
    apply Stored.step _ (g.selected.map rows) (fit g (by simp))
    · intro k hk
      exact reconstruct ok.1 hk
    · exact ih _ (fun x hx => fit x (by simp [hx])) ok.2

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
    {c limit} (gs : List Generation)
    (selected : entries gs = (needed g.val retained).filter (fun z =>
      search (plan tr) (extend points t.edits) z.lo z.hi))
    (aligned : ∀ gen ∈ gs, ∀ b ∈ gen.selected, matchesEntry b)
    (ok : consistent t s (gs.flatMap decoded))
    (fit : ∀ gen ∈ gs, ∀ rs ∈ gen.selected.map rows, Fits c limit rs)
    {disk x last ns} (v : Visit disk (fun z =>
      search (plan tr) (extend points t.edits) z.lo z.hi) g x last ns (gs.reverse.map (encoded c))) :
    ∃ outputs, List.Forall₂ Blocks (gs.map decoded) outputs ∧
    (HistoryVisit.accepted (fun k => search (plan tr) (extend points t.edits) k k)
      g.val ns outputs ↔
      Valid s (run s ((bs.filter (fun b => decide (g.val ≤ b.base))).flatMap Batch.edits)) t) := by
  have h := stored t c limit gs s fit ok
  rw [changes gs aligned,selected] at h
  simpa only [List.reverse_reverse] using
    HistoryPhysical.checkedConflict bs path scan ps covered eq held s t tr h gs.reverse rfl
      (fun gen mem => fit gen (List.mem_reverse.mp mem)) v

end PersistCollectionsProofKernel.HistoryPublication
