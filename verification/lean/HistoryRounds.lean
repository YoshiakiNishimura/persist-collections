import HistoryDispatch

namespace PersistCollectionsProofKernel.HistoryRounds
open Aeneas Aeneas.Std Result
open PersistCollections.BPlusTree.Cow.Sessions (Values)
open PersistCollections.BPlusTree.Cow.Sessions.MVCC
open PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection
open HistorySweep (K Context remaining)
open HistoryOrder (Walk candidatesOf)
open HistoryLinks (Node)

-- A blocked pin forces an actual minimum, even at u64::MAX.
theorem minimum {xs pins o} (scan : HistoryPins.Scan xs pins o) {b : K}
    (busy : (b,false) ∈ xs) :
    ∃ k, o = some k ∧ k.val ≤ b.val := by
  have live := (HistoryPins.membership scan b).mpr busy
  have low := watermark_le (b.val + 1) b.val pins live
  rw [← HistoryPins.low scan] at low
  cases o with
  | none => simp [HistoryPins.oldest] at low
  | some k =>
    simp [HistoryPins.oldest] at low
    exact ⟨k,rfl,by omega⟩

inductive Protection (ctx : Context) (pins : List Nat) (o : Option K)
    (log : List Segment) : Prop where
  | boundary (live : ctx.live = fun g => o.any (fun k => decide (k.val ≤ g)))
  | counts (live : ctx.live = protect .references ctx.current.val pins [])
  | marks (read : Node → Option Node) (x last : Node) (stop : K) (gs : List Nat)
      (oldest : o = some stop)
      (done : HistoryLinks.walk read stop x = some (last,gs))
      (covers : ∀ z ∈ log, stop.val ≤ z.base → z.base ∈ gs)
      (live : ctx.live = fun g => decide (g ∈ gs))

theorem protects {ctx : Context} {xs pins o log} (scan : HistoryPins.Scan xs pins o)
    {b : K} (busy : (b,false) ∈ xs) (p : Protection ctx pins o log)
    (z : Segment) (mem : z ∈ log) (need : b.val ≤ z.base) :
    ctx.live z.base = true := by
  obtain ⟨k,eq,lo⟩ := minimum scan busy
  cases p with
  | boundary live => simp [live,eq,lo.trans need]
  | counts live =>
    rw [live]
    exact protected_live .references ctx.current.val _ _ pins [z.base] (by simp) (by simp)
      ((HistoryPins.membership scan b).mpr busy) need
  | marks read x last stop gs oldest done covers live =>
    rw [oldest] at eq
    cases eq
    rw [live]
    exact decide_eq_true (covers z mem (lo.trans need))

theorem preserve {ctx : Context} {xs pins o log} (scan : HistoryPins.Scan xs pins o)
    {b : K} (busy : (b,false) ∈ xs) (p : Protection ctx pins o log)
    {c cs events final} (run : Walk ctx c cs events final) :
    needed b.val (remaining events log) = needed b.val log := by
  unfold needed remaining
  rw [List.filter_filter]
  apply List.filter_congr
  intro z mem
  by_cases h : b.val ≤ z.base
  · have keep := HistorySweep.preserved (HistoryOrder.sweep run) _
      (protects scan busy p z mem h)
    simp [keep]
  · simp [h]

open HistoryDispatch (Success reference)
open HistoryOrder (Candidate accepts)
abbrev Report := List Candidate × List Candidate

-- Each report pairs actual successful unlinks with the canonical budgeted
-- candidates. The active generation stays pinned while other pins can change.
inductive Rounds (b : K) : List Segment → List Report → List Segment → Prop where
  | done (log) : Rounds b log [] log
  | step {ctx : Context} {xs pins o log ds front n events final reports out}
      (scan : HistoryPins.Scan xs pins o) (busy : (b,false) ∈ xs)
      (p : Protection ctx pins o log) (success : Success ctx ds front)
      (run : Walk ctx (0#u64,0#u64) (candidatesOf front n) events final)
      (tail : Rounds b (remaining events log) reports out) :
      Rounds b log ((events.map Prod.fst,
        ((candidatesOf (reference ds) n).filter (accepts ctx)).take ctx.budget.val)
        :: reports) out

theorem invariant {b log reports out} (runs : Rounds b log reports out) :
    needed b.val out = needed b.val log ∧
    ∀ r ∈ reports, r.1 <+: r.2 := by
  induction runs with
  | done => simp
  | step scan busy p success run tail ih =>
    refine ⟨ih.1.trans (preserve scan busy p run),?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | mem
    · exact (HistoryDispatch.dispatch success run).2.2.1
    · exact ih.2 r mem

theorem conflict {b log reports out} (runs : Rounds b log reports out)
    (s : Values) (t : Trace) (q : Query t) :
    HistoryValid s (((needed b.val out).filter (intersects q)).map Segment.rows) t ↔
      Valid s (current s ((needed b.val log).map Segment.rows)) t := by
  rw [(invariant runs).1]
  exact adaptive_iff_scan (.start log : Adaptive b.val log log) s t q

-- Logical segments are ordered by replay time. New segments are appended
-- identically to the retained log and to a reference log without deletion.
inductive Timeline (b : K) : List Segment → List Segment → Prop where
  | start (log) : Timeline b log log
  | publish {retained full} (prior : Timeline b retained full) (batch : List Segment) :
      Timeline b (retained ++ batch) (full ++ batch)
  | sweep {retained full reports out} (prior : Timeline b retained full)
      (runs : Rounds b retained reports out) : Timeline b out full

theorem replay {b retained full} (path : Timeline b retained full) :
    needed b.val retained = needed b.val full := by
  induction path with
  | start => rfl
  | publish _ batch ih =>
    unfold needed at *
    rw [List.filter_append,List.filter_append,ih]
  | sweep _ runs ih => exact (invariant runs).1.trans ih

theorem later (low high : Nat) (le : low ≤ high) (log : List Segment) :
    needed high (needed low log) = needed high log := by
  unfold needed
  rw [List.filter_filter]
  apply List.filter_congr
  intro z _
  by_cases h : high ≤ z.base
  · simp [h,le.trans h]
  · simp [h]

theorem interleaved {b retained full} (path : Timeline b retained full)
    (snapshot : Nat) (le : b.val ≤ snapshot)
    (s : Values) (t : Trace) (q : Query t) :
    HistoryValid s (((needed snapshot retained).filter (intersects q)).map Segment.rows) t ↔
      Valid s (current s ((needed snapshot full).map Segment.rows)) t := by
  rw [← later b.val snapshot le retained,replay path,later b.val snapshot le full]
  exact adaptive_iff_scan (.start full : Adaptive snapshot full full) s t q

end PersistCollectionsProofKernel.HistoryRounds
