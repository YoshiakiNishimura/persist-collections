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

theorem later (low high : Nat) (le : low ≤ high) (log : List Segment) :
    needed high (needed low log) = needed high log := by
  unfold needed
  rw [List.filter_filter]
  apply List.filter_congr
  intro z _
  by_cases h : high ≤ z.base
  · simp [h,le.trans h]
  · simp [h]

-- Logical segments are ordered by replay time. New segments are appended
-- identically to the retained log and to a reference log without deletion.
inductive Timeline : K → List Segment → List Segment → Prop where
  | start {b} (log) : Timeline b log log
  | publish {b retained full} (prior : Timeline b retained full) (batch : List Segment) :
      Timeline b (retained ++ batch) (full ++ batch)
  | sweep {b retained full reports out} (prior : Timeline b retained full)
      (runs : Rounds b retained reports out) : Timeline b out full

  | advance {b next retained full} (prior : Timeline b retained full)
      (le : b.val ≤ next.val) : Timeline next retained full
  | unordered {b retained full ctx xs pins o cs events final}
      (prior : Timeline b retained full)
      (scan : HistoryPins.Scan xs pins o) (busy : (b,false) ∈ xs)
      (p : Protection ctx pins o retained)
      (run : Walk ctx (0#u64,0#u64) cs events final) :
      Timeline b (remaining events retained) full
  | idle {b retained full ctx cs events final}
      (prior : Timeline b retained full)
      (now : b = ctx.current) (empty : ctx.empty = true)
      (past : ∀ z ∈ full, z.base < b.val)
      (run : Walk ctx (0#u64,0#u64) cs events final) :
      Timeline b (remaining events retained) full

theorem replay {b retained full} (path : Timeline b retained full) :
    needed b.val retained = needed b.val full := by
  induction path with
  | start => rfl
  | publish _ batch ih =>
    unfold needed at *
    rw [List.filter_append,List.filter_append,ih]
  | sweep _ runs ih => exact (invariant runs).1.trans ih
  | @advance low high retained full _ le ih =>
    rw [← later _ _ le retained, ih, later _ _ le full]
  | unordered _ scan busy p run ih => exact (preserve scan busy p run).trans ih
  | @idle low retained full _ _ _ _ _ now empty past run ih =>
    unfold needed remaining at *
    rw [List.filter_filter, ← ih]
    apply List.filter_congr
    intro z hz
    by_cases h : low.val ≤ z.base
    · have m : z ∈ retained.filter (fun x => decide (low.val ≤ x.base)) := List.mem_filter.mpr ⟨hz,decide_eq_true h⟩
      rw [ih] at m
      exact False.elim (Nat.not_lt_of_ge h (past z (List.mem_filter.mp m).1))
    · simp [h]

theorem interleaved {b retained full} (path : Timeline b retained full)
    (snapshot : Nat) (le : b.val ≤ snapshot)
    (s : Values) (t : Trace) (q : Query t) :
    HistoryValid s (((needed snapshot retained).filter (intersects q)).map Segment.rows) t ↔
      Valid s (current s ((needed snapshot full).map Segment.rows)) t := by
  rw [← later b.val snapshot le retained,replay path,later b.val snapshot le full]
  exact adaptive_iff_scan (.start full : Adaptive snapshot full full) s t q

-- Existing pins may disappear in any order. A newly observed pin must
-- come from the previous publication or a later one.
theorem rollover {xs pins o ys next z} (previous : HistoryPins.Scan xs pins o)
    (fresh : HistoryPins.Scan ys next z) (now after : K) (forward : now.val ≤ after.val)
    (acquired : ∀ g : K, (g,false) ∈ ys → (g,false) ∈ xs ∨ now.val ≤ g.val) :
    HistoryPins.oldest o now.val ≤ HistoryPins.oldest z after.val := by
  rw [HistoryPins.low previous, HistoryPins.low fresh]
  have base : watermark now.val pins ≤ now.val := by
    clear previous
    induction pins with
    | nil => exact Nat.le_refl _
    | cons a ps ih => exact Nat.le_trans (min_le_right _ _) ih
  have each : ∀ g ∈ next, watermark now.val pins ≤ g := by
    intro g hg
    by_cases h : g < 2 ^ 64
    · let k : K := UScalar.ofNatCore g h
      have eq : k.val = g := by simp [k]
      rw [← eq] at hg ⊢
      rcases acquired k ((HistoryPins.membership fresh k).mp hg) with old | new
      · exact watermark_le _ _ _ ((HistoryPins.membership previous k).mpr old)
      · exact base.trans new
    · exact base.trans (Nat.le_trans (Nat.le_of_lt now.hBounds) (Nat.le_of_not_lt h))
  clear fresh
  induction next with
  | nil => exact base.trans forward
  | cons a rest ih =>
    exact le_min (each a (by simp)) (ih (fun g hg => each g (by simp [hg])))

theorem advance_scan {b retained full} (path : Timeline b retained full)
    {xs pins o ys next z} (previous : HistoryPins.Scan xs pins o)
    (fresh : HistoryPins.Scan ys next z) (now after : K) (forward : now.val ≤ after.val)
    (acquired : ∀ g : K, (g,false) ∈ ys → (g,false) ∈ xs ∨ now.val ≤ g.val)
    (start : b.val = HistoryPins.oldest o now.val)
    (floor : K) (finish : floor.val = HistoryPins.oldest z after.val) :
    Timeline floor retained full ∧ ∀ g : K, (g,false) ∈ ys →
      needed g.val retained = needed g.val full := by
  have le : b.val ≤ floor.val := by
    rw [start,finish]; exact rollover previous fresh now after forward acquired
  have path' := Timeline.advance path le
  refine ⟨path',?_⟩
  intro g hg
  have active : floor.val ≤ g.val := by
    rw [finish,HistoryPins.low fresh]
    exact watermark_le _ _ _ ((HistoryPins.membership fresh g).mpr hg)
  rw [← later _ _ active retained,replay path',later _ _ active full]

-- Serialized anchor observations. The set denotes generations with at
-- least one live subscription. Release removes only the last holder.
inductive Activity : K → (K → Prop) → K → (K → Prop) → Prop where
  | start (now live) : Activity now live now live
  | publish {now live mid active next} (prior : Activity now live mid active)
      (forward : mid.val ≤ next.val) : Activity now live next active
  | capture {now live mid active} (prior : Activity now live mid active)
      (handle : K) (checked : handle = mid) :
      Activity now live mid (fun g => active g ∨ g = handle)
  | release {now live mid active} (prior : Activity now live mid active)
      (last : K) : Activity now live mid (fun g => active g ∧ g ≠ last)

theorem registration {now live after active} (steps : Activity now live after active) :
    now.val ≤ after.val ∧ ∀ g, active g → live g ∨ now.val ≤ g.val := by
  induction steps with
  | start => exact ⟨Nat.le_refl _,fun _ h => Or.inl h⟩
  | publish _ forward ih => exact ⟨ih.1.trans forward,ih.2⟩
  | capture _ handle checked ih =>
    refine ⟨ih.1,fun g h => ?_⟩
    rcases h with old | eq
    · exact ih.2 g old
    · exact Or.inr (by rw [eq,checked]; exact ih.1)
  | release _ _ ih => exact ⟨ih.1,fun g h => ih.2 g h.1⟩

theorem between_scans {b retained full} (path : Timeline b retained full)
    {xs pins o ys next z} (previous : HistoryPins.Scan xs pins o)
    (fresh : HistoryPins.Scan ys next z) {now after : K}
    (steps : Activity now (fun g => (g,false) ∈ xs) after (fun g => (g,false) ∈ ys))
    (start : b.val = HistoryPins.oldest o now.val)
    (floor : K) (finish : floor.val = HistoryPins.oldest z after.val) :
    Timeline floor retained full ∧ ∀ g : K, (g,false) ∈ ys →
      needed g.val retained = needed g.val full :=
  advance_scan path previous fresh now after (registration steps).1
    (registration steps).2 start floor finish

end PersistCollectionsProofKernel.HistoryRounds
