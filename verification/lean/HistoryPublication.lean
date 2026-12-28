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

-- Selection may depend on block position, even for equal rows.
inductive Selection (t : Trace) : List Row → List Row → Prop where
  | nil : Selection t [] []
  | keep {xs ys} (r : Row) (tail : Selection t xs ys) :
      Selection t (r::xs) (r::ys)
  | skip {xs ys} (r : Row) (miss : ¬ touches t r.key) (tail : Selection t xs ys) :
      Selection t (r::xs) ys

theorem selectedReplay {t xs ys} (sel : Selection t xs ys)
    (a b : Values) (same : ∀ k, touches t k → a k = b k)
    (full : consistent t a xs) :
    consistent t b ys ∧
    ∀ k, touches t k → run a (xs.map edit) k = run b (ys.map edit) k := by
  induction sel generalizing a b with
  | nil => exact ⟨trivial,same⟩
  | keep r tail ih =>
    obtain ⟨old,rest⟩ := full
    have agree : ∀ k, touches t k → put a (edit r) k = put b (edit r) k := by
      intro k hk
      simp [put,same k hk]
    obtain ⟨ok,last⟩ := ih _ _ agree rest
    exact ⟨⟨fun hk => (old hk).trans (same _ hk),ok⟩,last⟩
  | skip r miss tail ih =>
    have agree : ∀ k, touches t k → put a (edit r) k = b k := by
      intro k hk
      have ne : k ≠ r.key := fun eq => miss (eq ▸ hk)
      simp [put,edit,ne,same k hk]
    exact ih _ _ agree full.2

theorem fromEdits {t s es ys} (sel : Selection t (capture s es) ys) :
    consistent t s ys := by
  apply (selectedReplay sel s s (fun _ _ => rfl) ?_).1
  clear sel
  induction es generalizing s with
  | nil => trivial
  | cons e es ih => exact ⟨fun _ => rfl,ih⟩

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

def pick {t : Trace} {ranges points} (tr : Track t.reads ranges points) (z : Segment) :=
  search (plan tr) (extend points t.edits) z.lo z.hi

theorem coveredKey {t : Trace} {ranges points} (tr : Track t.reads ranges points)
    (z : Segment) (e : Change) (mem : e ∈ z.rows) (touch : touches t e.1) :
    pick (t := t) tr z = true := by
  obtain ⟨lo,hi⟩ := z.covers e mem
  obtain ⟨r,hr,left,right⟩ := (HistoryRequests.exact_keys tr e.1).mpr touch
  exact (HistoryIntervals.search_spec _ _ (lo.trans hi)).mpr
    ⟨r,hr,left.trans hi,lo.trans right⟩

-- Advance through every block, including blocks a reader will skip.
def published (s : Values) : List Segment → List (Segment × List Row)
  | [] => []
  | z::zs => (z,capture s z.rows) :: published (run s z.rows) zs

theorem keepOrSkip {t : Trace} {xs ys} (tail : Selection t xs ys)
    (s : Values) (es : List Change) (keep : Bool)
    (safe : ∀ e ∈ es, touches t e.1 → keep = true) :
    Selection t (capture s es ++ xs) ((if keep then capture s es else []) ++ ys) := by
  induction es generalizing s with
  | nil => cases keep <;> simpa [capture] using tail
  | cons e es ih =>
    have rest := ih (put s e) (fun x hx => safe x (by simp [hx]))
    cases keep with
    | true => exact .keep _ rest
    | false => exact .skip _ (fun h => Bool.false_ne_true (safe e (by simp) h)) rest

theorem selection {t : Trace} {ranges points} (tr : Track t.reads ranges points)
    (s : Values) (zs : List Segment) :
    Selection t (capture s (zs.flatMap Segment.rows))
      (((published s zs).filter (fun b => pick (t := t) tr b.1)).flatMap Prod.snd) := by
  have split (a : Values) (es rest : List Change) :
      capture a (es ++ rest) = capture a es ++ capture (run a es) rest := by
    induction es generalizing a with
    | nil => rfl
    | cons e es ih => simp [capture,ih,run]
  induction zs generalizing s with
  | nil => exact .nil
  | cons z zs ih =>
    have h := keepOrSkip (ih (run s z.rows)) s z.rows _ (coveredKey (t := t) tr z)
    rw [List.flatMap_cons,split,published,List.filter_cons]
    cases eq : pick (t := t) tr z <;> simp [eq] at h ⊢ <;> exact h

def layout (gs : List Generation) :=
  (gs.flatMap Generation.selected).map (fun b => (b.entry,rows b))

theorem projections (gs : List Generation) :
    (layout gs).map Prod.fst = entries gs ∧
    (layout gs).flatMap Prod.snd = gs.flatMap decoded := by
  simp [layout,entries,List.map_map,List.map_flatMap,List.flatMap_map,List.flatMap_assoc,
    Function.comp_def]
  rfl

theorem publication (s : Values) (zs : List Segment) (keep : Segment → Bool) :
    let picked := (published s zs).filter (fun b => keep b.1)
    picked.map Prod.fst = zs.filter keep ∧
    ∀ p ∈ picked, p.2.map edit = p.1.rows := by
  have round (a : Values) (es : List Change) : (capture a es).map edit = es := by
    induction es generalizing a with
    | nil => rfl
    | cons e es ih => simp [capture,edit,ih]
  induction zs generalizing s with
  | nil => simp [published]
  | cons z zs ih =>
    obtain ⟨order,aligned⟩ := ih (run s z.rows)
    simp at aligned
    cases eq : keep z <;> simp [published,eq,round,order] <;> exact aligned

theorem conflict {floor retained} (bs : List Batch)
    (path : HistoryRounds.Timeline floor retained (journal (bs.map build)))
    {xs pins o a d now} (scan : HistoryPins.Scan xs pins o) (ps : Probes a xs d)
    (covered : Covered a xs) (eq : floor.val = HistoryPins.oldest o now)
    {g : K} (held : live d g) (s : Values) (t : Trace)
    {ranges points} (tr : Track t.reads ranges points)
    {c limit} (gs : List Generation)
    (written : layout gs = (published s (needed g.val retained)).filter
      (fun b => pick (t := t) tr b.1))
    (fit : ∀ gen ∈ gs, ∀ rs ∈ gen.selected.map rows, Fits c limit rs)
    {disk x last ns} (v : Visit disk (fun z =>
      search (plan tr) (extend points t.edits) z.lo z.hi) g x last ns (gs.reverse.map (encoded c))) :
    ∃ outputs, List.Forall₂ Blocks (gs.map decoded) outputs ∧
    (HistoryVisit.accepted (fun k => search (plan tr) (extend points t.edits) k k)
      g.val ns outputs ↔
      Valid s (run s ((bs.filter (fun b => decide (g.val ≤ b.base))).flatMap Batch.edits)) t) := by
  obtain ⟨fst,snd⟩ := projections gs
  obtain ⟨selected,matched⟩ := publication s (needed g.val retained) (pick (t := t) tr)
  rw [← written,fst] at selected
  rw [← written] at matched
  have aligned : ∀ gen ∈ gs, ∀ b ∈ gen.selected, matchesEntry b := by
    intro gen hg b hb
    exact matched (b.entry,rows b) (List.mem_map.mpr
      ⟨b,List.mem_flatMap.mpr ⟨gen,hg,hb⟩,rfl⟩)
  have sel := selection (t := t) tr s (needed g.val retained)
  rw [← written,snd] at sel
  have h := stored t c limit gs s fit (fromEdits sel)
  rw [changes gs aligned,selected] at h
  simpa only [List.reverse_reverse] using
    HistoryPhysical.checkedConflict bs path scan ps covered eq held s t tr h gs.reverse rfl
      (fun gen mem => fit gen (List.mem_reverse.mp mem)) v

end PersistCollectionsProofKernel.HistoryPublication
