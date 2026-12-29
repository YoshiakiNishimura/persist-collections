import Generated.Funs
import DurableSessions

namespace PersistCollectionsProofKernel.HistorySweep
open Aeneas Aeneas.Std Result
open PersistCollections.BPlusTree.Cow.Sessions (Values)
open PersistCollections.BPlusTree.Cow.Sessions.MVCC
open PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection
abbrev K := Std.U64
abbrev Counts := K × K
abbrev limit := 18446744073709551615

theorem stop_spec (n budget : K) (auto : Bool) (ns : Std.U128) :
    history_gc.stop n budget auto ns = ok
      (decide (n.val ≥ budget.val ∨ (auto ∧ n.val > 0 ∧ ns.val ≥ 10000000))) := by
  have h : n ≥ budget ↔ n.val ≥ budget.val := Iff.rfl
  have p : n > 0#u64 ↔ n.val > 0 := Iff.rfl
  have t : ns ≥ 10000000#u128 ↔ ns.val ≥ 10000000 := Iff.rfl
  cases auto <;> by_cases b : n.val ≥ budget.val <;> by_cases pos : n.val > 0 <;>
    simp [history_gc.stop,h,p,t,b,pos]

theorem removable_spec (g : Option K) (live : Bool) (cut now : K) (empty : Bool) :
    history_gc.removable g live cut now empty = ok
      (decide (live = false ∧ ∀ k, g = some k → k < cut ∨ (empty ∧ k ≥ now))) := by
  cases g with
  | none => cases live <;> simp [history_gc.removable]
  | some k =>
    cases live <;> cases empty <;> by_cases lt : k < cut <;>
      simp only [history_gc.removable,lt] <;> simp_all

theorem failed (c : Counts) (size : K) :
    history_gc.account c.1 c.2 size false = ok c := by cases c; rfl

def plus (a b : K) := core.num.U64.saturating_add a b
theorem plus_value (x y : K) : (plus x y).val = min limit (x.val + y.val) := by
  simp only [plus,core.num.U64.saturating_add,UScalar.saturating_add,UScalar.val,BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by scalar_tac)]
  rw [UScalar.max_UScalarTy_U64_eq,U64.max_eq]

def add (c : Counts) (size : K) : Counts := (plus c.1 1#u64,plus c.2 size)

theorem account_spec (c : Counts) (size : K) :
    history_gc.account c.1 c.2 size true = ok (add c size) := by
  simp [history_gc.account,add,plus,lift]

theorem advance (c : Counts) (budget size : K) (auto : Bool) (ns : Std.U128)
    (go : history_gc.stop c.1 budget auto ns = ok false) :
    (add c size).1.val = c.1.val + 1 ∧ (add c size).1.val ≤ budget.val := by
  rw [stop_spec] at go
  simp at go
  have bound : budget.val ≤ limit := Nat.le_of_lt_succ budget.hBounds
  change (plus c.1 1#u64).val = _ ∧ (plus c.1 1#u64).val ≤ _
  rw [plus_value]
  change min limit (c.1.val+1) = _ ∧ min limit (c.1.val+1) ≤ _
  omega

structure Context where
  budget : K
  auto : Bool
  cut : K
  current : K
  live : Nat → Bool
  empty : Bool

def allowed (ctx : Context) (g : Option K) :=
  history_gc.removable g (g.any fun k => ctx.live k.val) ctx.cut ctx.current ctx.empty

-- Trace of successful unlinks. Skips leave all counters unchanged. Any
-- prefix may terminate (end, time limit, metadata failure, or interruption).
-- A failed unlink is absent from the trace by account_spec and failed.
inductive Prefix (ctx : Context) : Counts → List (Option K × K) → Counts → Prop where
  | halt (c) : Prefix ctx c [] c
  | unlink (c g size ns rest final)
      (go : history_gc.stop c.1 ctx.budget ctx.auto ns = ok false)
      (can : allowed ctx g = ok true)
      (tail : Prefix ctx (add c size) rest final) :
      Prefix ctx c ((g,size)::rest) final

def deleted (events : List (Option K × K)) (base : Nat) :=
  events.any fun e => e.1.any fun g => decide (base = g.val)

theorem totals {ctx : Context} {c final : Counts} {events}
    (run : Prefix ctx c events final) (initial : c.1.val ≤ ctx.budget.val) :
    final.1.val = c.1.val + events.length ∧ final.1.val ≤ ctx.budget.val ∧
    final.2.val = min limit (c.2.val + (events.map fun e => e.2.val).sum) := by
  induction run with
  | halt c =>
    have h : c.2.val ≤ limit := Nat.le_of_lt_succ c.2.hBounds
    simp [initial,min_eq_right h]
  | unlink c g size ns rest final go can tail ih =>
    obtain ⟨inc,le⟩ := advance c _ size _ _ go
    obtain ⟨n,cap,bytes⟩ := ih le
    have charge : (add c size).2.val = min limit (c.2.val+size.val) := plus_value _ _
    rw [charge] at bytes
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    omega

-- With no budget, even a reordered candidate stream cannot unlink a file.
theorem zeroBudget {ctx : Context} {final : Counts} {events}
    (zero : ctx.budget = 0#u64)
    (run : Prefix ctx (0#u64,0#u64) events final) :
    events = [] ∧ final = (0#u64,0#u64) := by
  cases run with
  | halt => exact ⟨rfl,rfl⟩
  | unlink => simp_all [stop_spec]

theorem preserved {ctx : Context} {c final : Counts} {events}
    (run : Prefix ctx c events final) (g : Nat) (live : ctx.live g = true) :
    deleted events g = false := by
  induction run with
  | halt => rfl
  | unlink c gen size ns rest final go can tail ih =>
    unfold allowed at can
    rw [removable_spec] at can
    cases gen with
    | none => simpa [deleted] using ih
    | some k =>
      have ne : g ≠ k.val := by
        intro eq
        subst g
        simp [live] at can
      simpa [deleted,ne] using ih

def remaining (events : List (Option K × K)) (log : List Segment) :=
  log.filter fun x => !(deleted events x.base)

theorem prefix_safe {ctx : Context} {c final : Counts} {events}
    (run : Prefix ctx c events final) (mode : Strategy) (pins chain : List Nat)
    (bound : ctx.live = protect mode ctx.current.val pins chain)
    (b : Nat) (live : b ∈ pins) (sorted : chain.Pairwise (· > ·))
    (log : List Segment) (complete : ∀ z ∈ log, b ≤ z.base → z.base ∈ chain) :
    needed b (remaining events log) = needed b log := by
  induction log with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun z hz => complete z (by simp [hz]))
    unfold remaining needed at *
    by_cases h : b ≤ x.base
    · have keep := protected_live mode ctx.current.val b x.base pins chain sorted
        (complete x (by simp) h) live h
      rw [← bound] at keep
      simp [preserved run _ keep,h,tail]
    · cases e : deleted events x.base <;> simp [h,e,tail]

theorem prefix_equivalent {ctx : Context} {c final : Counts} {events}
    (run : Prefix ctx c events final) (mode : Strategy) (pins chain : List Nat)
    (bound : ctx.live = protect mode ctx.current.val pins chain)
    (b : Nat) (live : b ∈ pins) (sorted : chain.Pairwise (· > ·))
    (log : List Segment) (complete : ∀ z ∈ log, b ≤ z.base → z.base ∈ chain)
    (s : Values) (t : Trace) (q : Query t) :
    HistoryValid s (((needed b (remaining events log)).filter (intersects q)).map Segment.rows) t ↔
      Valid s (current s ((needed b log).map Segment.rows)) t := by
  rw [prefix_safe run mode pins chain bound b live sorted log complete]
  exact adaptive_iff_scan (.start log : Adaptive b log log) s t q

theorem first_allowed (budget : K) (ns : Std.U128) (pos : 0 < budget.val) :
    history_gc.stop 0#u64 budget true ns = ok false := by
  rw [stop_spec]
  simp [Nat.ne_of_gt pos]

theorem deadline (n budget : K) (ns : Std.U128)
    (started : 0 < n.val) (late : 10000000 ≤ ns.val) :
    history_gc.stop n budget true ns = ok true := by
  simp [stop_spec,started,late]

theorem paced (n cap : K) :
    ∃ out, history_gc.paced_budget n cap = ok out ∧
      out.val = min ((n.val + 3) / 4) cap.val := by
  by_cases zero : n = 0#u64
  · subst n; exact ⟨_,rfl,by simp⟩
  have pos : 0 < n.val := Nat.pos_of_ne_zero (fun h => zero (UScalar.eq_of_val_eq h))
  have sub := UScalar.sub_spec (x := n) (y := 1#u64) pos
  cases e : n - 1#u64 with
  | ret i =>
    rw [e] at sub
    simp at sub
    obtain ⟨q,div,dv⟩ := UScalar.div_spec i (y := 4#u64) (by simp)
    change q.val = i.val / 4 at dv
    have hi : n.val ≤ UScalar.max UScalarTy.U64 := by scalar_tac
    have add := UScalar.add_spec (x := 1#u64) (y := q) (by change 1 + q.val ≤ _; omega)
    cases a : 1#u64 + q with
    | ret z =>
      rw [a] at add
      simp at add
      have lt : z < cap ↔ z.val < cap.val := Iff.rfl
      simp only [history_gc.paced_budget,zero,ite_false,e,div,a,bind_ok,lt]
      split <;> exact ⟨_,rfl,by omega⟩
    | _ => rw [a] at add; simp at add
  | _ => rw [e] at sub; simp at sub

-- limitMax is the smaller of usize::MAX and u64::MAX. Both lists of
-- directory entries fit together in the address space of the process.
theorem countPrefix (cap full short : K) (deltas stages limitMax : Nat)
    (fits : deltas + stages ≤ limitMax)
    (allCount : full.val = deltas + stages)
    (partialCount : short.val =
      min deltas (min (4 * cap.val) limitMax - stages) + stages) :
    history_gc.paced_budget short cap = history_gc.paced_budget full cap := by
  obtain ⟨x,hx,ex⟩ := paced short cap
  obtain ⟨y,hy,ey⟩ := paced full cap
  have eq : x = y := UScalar.eq_of_val_eq (by omega)
  rw [hx,hy,eq]

theorem pacedPrefix {ctx : Context} {final : Counts} {events} {n cap : K}
    (configured : history_gc.paced_budget n cap = ok ctx.budget)
    (run : Prefix ctx (0#u64,0#u64) events final) :
    events.length ≤ cap.val ∧ events.length ≤ (n.val + 3) / 4 ∧
    ∀ g, ctx.live g = true → deleted events g = false := by
  obtain ⟨out,h,spec⟩ := paced n cap
  rw [configured] at h
  have eq : ctx.budget = out := by simpa using h
  rw [← eq] at spec
  obtain ⟨count,le,_⟩ := totals run (Nat.zero_le _)
  simp at count
  exact ⟨by omega,by omega,preserved run⟩

-- Completed requests only. Busy acquisition cannot change the log.
-- A caller can require a blocking pass after a bounded number of skips.
inductive Scheduled (cap g : Nat) : Nat → Nat → Nat → List (Option K × K) → Prop where
  | start : Scheduled cap g 0 0 0 []
  | busy {skips runs streak events} (prior : Scheduled cap g skips runs streak events)
      (canSkip : streak < cap) : Scheduled cap g (skips+1) runs (streak+1) events
  | acquired {skips runs streak events ctx final more}
      (prior : Scheduled cap g skips runs streak events)
      (pass : Prefix ctx (0#u64,0#u64) more final) (live : ctx.live g = true) :
      Scheduled cap g skips (runs+1) 0 (events ++ more)

theorem scheduledSafe {cap g skips runs streak events}
    (trace : Scheduled cap g skips runs streak events) :
    streak ≤ cap ∧ skips ≤ cap * runs + streak ∧ deleted events g = false := by
  induction trace with
  | start => simp [deleted]
  | busy _ can ih => exact ⟨can,by omega,ih.2.2⟩
  | acquired _ pass live ih =>
    refine ⟨Nat.zero_le _,?_,?_⟩
    · rw [Nat.mul_succ]; omega
    · have kept := preserved pass _ live
      simpa only [deleted,List.any_append,Bool.or_eq_false_iff] using
        And.intro ih.2.2 kept

-- A live pin rules out the orphan exception. The count shortcut is
-- restricted to deltas; staging entries are still added independently.
theorem zeroCandidates (gs : List K) (live : K → Bool) (cut now : K)
    (guard : cut.val = 0 ∨ ∀ g, live g = true) (stages room : Nat)
    (eligible : K → Bool)
    (spec : ∀ g, eligible g = true ↔
      history_gc.removable (some g) (live g) cut now false = ok true) :
    ((gs.filter eligible).take room).length + stages = stages := by
  have reject (g : K) : eligible g = false := by
    rw [Bool.eq_false_iff, ne_eq, spec, removable_spec]
    rcases guard with h | h
    · simp [h]
    · simp [h g]
  simp [reject]

-- A completed sweep feeds its removal count back into the next cap.
-- Clamp absorbs saturation even at the machine maximum.
def ramp (initial ceiling removed word : Nat) :=
  max (min (max initial 1) ceiling)
    (min (min (removed + max 1 (removed / 4)) word) ceiling)

theorem rampBound (initial ceiling removed word : Nat) (fits : ceiling ≤ word) :
    let next := ramp initial ceiling removed word
    next ≤ ceiling ∧ (0 < ceiling → 0 < next) ∧
    (removed = 0 → next = min (max initial 1) ceiling) ∧
    next = max (min (max initial 1) ceiling)
      (min (removed + max 1 (removed / 4)) ceiling) := by
  unfold ramp
  dsimp
  omega

theorem rampPaced (initial ceiling removed word : Nat) (fits : ceiling ≤ word)
    (n cap : K) (eq : cap.val = ramp initial ceiling removed word) :
    ∃ out, history_gc.paced_budget n cap = ok out ∧ out.val ≤ ceiling ∧
      (0 < ceiling → 0 < n.val → 0 < out.val) := by
  obtain ⟨out,run,h⟩ := paced n cap
  obtain ⟨bound,pos,_⟩ := rampBound initial ceiling removed word fits
  exact ⟨out,run,by omega,by omega⟩

theorem additiveBound (floor ceiling prev n step word : Nat)
    (base : floor ≤ prev) (bound : prev ≤ ceiling) (fits : ceiling ≤ word)
    (removed : n ≤ prev) :
    let raw := if n = 0 then floor else if n = prev then min (n + step) word else max n (prev / 2)
    let next := min (max raw floor) ceiling
    floor ≤ next ∧ next ≤ ceiling ∧ (n = 0 → next = floor) ∧
    (0 < n ∧ n < prev → prev / 2 ≤ next ∧ next ≤ prev) ∧
    (0 < n ∧ n = prev → next = min (prev + step) ceiling) := by
  dsimp
  split <;> first | omega | split <;> omega

-- Per-call accounting for the benchmark. A burst clears when cumulative
-- removals catch cumulative arrivals, regardless of the pacing policy.
theorem backlogStep (created removed pending arrivals swept : Nat)
    (balanced : created = removed + pending)
    (available : swept ≤ pending + arrivals) :
    let left := pending + arrivals - swept
    created + arrivals = removed + swept + left ∧
    (left = 0 ↔ created + arrivals = removed + swept) ∧
    (arrivals < swept → left < pending) := by
  dsimp
  omega


theorem steadyEight (n cap : K) (left : Nat) (eligible : n.val = left + 8)
    (room : 8 ≤ cap.val) (low : 21 ≤ left) (high : left ≤ 24) :
    ∃ out, history_gc.paced_budget n cap = ok out ∧
      out.val = 8 ∧ n.val - out.val = left := by
  obtain ⟨out, run, bound⟩ := paced n cap
  exact ⟨out, run, by omega, by omega⟩

def floorBudget (available cap minimum quarter : Nat) :=
  max quarter (min (min minimum cap) available)

theorem floorBounds (n cap : K) (minimum : Nat) :
    ∃ out, history_gc.paced_budget n cap = ok out ∧
      let b := floorBudget n.val cap.val minimum out.val
      b ≤ cap.val ∧ b ≤ n.val ∧ out.val ≤ b ∧
        (minimum = 0 → b = out.val) ∧
        (n.val ≤ minimum → n.val ≤ cap.val → b = n.val) := by
  obtain ⟨out, run, bound⟩ := paced n cap
  refine ⟨out, run, ?_⟩
  dsimp [floorBudget]
  omega

-- Assuming the entire budget can be removed, eight arrivals cannot
-- sustain a positive backlog when the allowance and minimum reach 16.
theorem catchUpEight (left cap minimum quarter : Nat)
    (room : 16 ≤ cap) (floor : 16 ≤ minimum) :
    left + 8 - floorBudget (left + 8) cap minimum quarter ≤ left - 8 := by
  unfold floorBudget
  omega

end PersistCollectionsProofKernel.HistorySweep
