import ReplicaCost
import DurableSessions

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.HistoryGc
open Aeneas Aeneas.Std Result
open ReplicaCost (K cap plus times addSpec mulSpec)
open PersistCollections.BPlusTree.Cow.Sessions (Values)
open PersistCollections.BPlusTree.Cow.Sessions.MVCC
open PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection

def score (unit files : K) (same : Bool) :=
  plus (times unit files) (if same then 0#u64 else 20#u64)

theorem cost_spec (u n : K) (same : Bool) :
    history_gc.cost u n same = ok (score u n same) := by
  cases same <;> simp [history_gc.cost, score, mulSpec,addSpec]

def better (a b : K) (active : Bool) :=
  decide (a.val < b.val ∨ (a.val = b.val ∧ active = true))

theorem prefer_spec (a b : K) (active : Bool) :
    replica.prefer a b active = ok (better a b active) := by
  have eq : a = b ↔ a.val = b.val :=
    ⟨fun e => congrArg _ e, UScalar.eq_of_val_eq⟩
  have lt : a < b ↔ a.val < b.val := Iff.rfl
  cases active <;> by_cases l : a.val < b.val <;> by_cases e : a.val = b.val <;>
    simp [replica.prefer,better,lt,eq,l,e]

def winner (a w r m : K) : K :=
  if better r w (decide (a = 1#u64)) then
    if better m r (decide (a = 2#u64)) then 2#u64 else 1#u64
  else if better m w (decide (a = 2#u64)) then 2#u64 else 0#u64

theorem winner_spec (a w r m : K) :
    history_gc.winner a w r m = ok (winner a w r m) := by
  simp only [history_gc.winner,prefer_spec,bind_ok,winner]
  split <;> split <;> rfl

def price (w r m i : K) := if i = 0#u64 then w.val else if i = 1#u64 then r.val else m.val

theorem optimum (a w r m : K) :
    price w r m (winner a w r m) = min (min w.val r.val) m.val := by
  unfold winner better
  split_ifs <;> simp_all [price] <;> omega

theorem gate_spec (e g p n : K) :
    history_gc.gate e g p n = ok (if e > 0#u64 then 2#u64 else
      if g > 0#u64 ∧ p > 0#u64 ∧ n > 0#u64 then 1#u64 else 0#u64) := by
  unfold history_gc.gate
  split_ifs <;> first | rfl | tauto

theorem policy_spec (n bytes budget growth e : K) :
    history_gc.policy n bytes budget growth e = ok
      (if n > budget ∨ bytes ≥ 67108864#u64 then 2#u64 else
       if growth ≥ 4#u64 ∧ e > 2#u64 then 1#u64 else 0#u64) := by
  unfold history_gc.policy
  split_ifs <;> first | rfl | tauto


theorem backoff_spec (ms top : K) :
    history_gc.backoff ms top = ok (if plus ms ms > top then top else plus ms ms) := by
  simp only [history_gc.backoff,lift,addSpec,bind_ok]
  split <;> rfl

theorem delay_spec (ms removed elapsed eligible bytes growth : K) :
    history_gc.delay ms removed elapsed eligible bytes growth =
    ok (if removed = 0#u64 ∨ elapsed > 10000000#u64 then
        if plus ms ms > 30000#u64 then 30000#u64 else plus ms ms
      else if eligible > removed ∨ bytes ≥ 67108864#u64 ∨ growth ≥ 4#u64 then 250#u64
      else 2000#u64) := by
  simp only [history_gc.delay,backoff_spec]
  split_ifs <;> first | rfl | tauto

theorem budget_spec (n removed elapsed : K) :
    ∃ out, history_gc.budget n removed elapsed = ok out ∧ out.val =
    (if elapsed > 10000000#u64 then max 1 (n.val / 2)
     else if removed ≥ n ∧ elapsed < 5000000#u64 then min 256 (n.val+n.val)
     else n.val) := by
  obtain ⟨q,div,dv⟩ := UScalar.div_spec n (y := 2#u64) (by simp)
  have small : n < 2#u64 ↔ n.val < 2 := Iff.rfl
  have big : n ≥ 128#u64 ↔ n.val ≥ 128 := Iff.rfl
  have dbl (h : n.val < 128) : ∃ z : K, n+n = ok z ∧ z.val = n.val+n.val := by
    change ∃ z, UScalar.add n n = ok z ∧ _
    rw [UScalar.add,UScalar.tryMk,UScalar.tryMkOpt]
    split
    · exact ⟨_,rfl,by simp⟩
    next bad => simp [UScalar.check_bounds] at bad; omega
  change q.val = n.val / 2 at dv
  simp only [history_gc.budget,small,big,div]
  split_ifs <;> first | (exact ⟨_,rfl,by omega⟩) | (exact ⟨_,rfl,by simp only [UScalar.ofNatCore_val_eq]; omega⟩) | (rw [min_eq_right (by omega : n.val+n.val ≤ 256)]; exact dbl (by omega)) | tauto

theorem cost_nat (u n : K) (same : Bool) :
    (score u n same).val = min Planner.limit (u.val*n.val + if same then 0 else 20) := by
  cases same <;> simp only [score,plus,times,cap,UScalar.ofNatCore_val_eq] <;>
    simp; omega

def recommend (a n u v z : K) : Result K := do
  let w ← history_gc.cost u n (decide (a = 0#u64))
  let r ← history_gc.cost v n (decide (a = 1#u64))
  let m ← history_gc.cost z n (decide (a = 2#u64))
  history_gc.winner a w r m

theorem optimal_recommendation (a n u v z : K) :
    let w := score u n (decide (a = 0#u64))
    let r := score v n (decide (a = 1#u64))
    let m := score z n (decide (a = 2#u64))
    ∃ i, recommend a n u v z = ok i ∧ (i = 0#u64 ∨ i = 1#u64 ∨ i = 2#u64) ∧
      price w r m i = min (min w.val r.val) m.val := by
  intro w r m
  refine ⟨winner a w r m, ?_, ?_, optimum a w r m⟩
  · simp only [recommend,cost_spec,bind_ok,winner_spec,w,r,m]
  · unfold winner; split_ifs <;> simp

def install (a best : K) (valid confirmed : Bool) : Result K := do
  let wait ← replica.hold valid (decide (best ≠ a)) confirmed
  ok (if wait then a else best)

theorem installation (a best : K) (valid confirmed : Bool) :
    install a best valid confirmed =
    ok (if valid ∧ best ≠ a ∧ ¬confirmed then a else best) := by
  cases valid <;> cases confirmed <;> by_cases h : best = a <;>
    simp [install,replica.hold,h]

-- With the incumbent valid, the controller may only retain it or install
-- the minimum. Confirmation removes even this one-step exception.
theorem confirmed_minimum (a w r m : K) (confirmed : Bool) :
    ∃ i, install a (winner a w r m) true confirmed = ok i ∧
      price w r m i ≤ price w r m a ∧
      (confirmed → price w r m i = min (min w.val r.val) m.val) := by
  rw [installation]
  refine ⟨_, rfl, ?_, ?_⟩
  · split
    · exact le_rfl
    · rw [optimum]; unfold price; split_ifs <;> omega
  · intro h
    simp [h,optimum]

-- In a gap-only observation tracing is the sole feasible mode.
theorem trace_only (a : K) (confirmed : Bool) :
    install a 2#u64 (decide (a = 2#u64)) confirmed = ok 2#u64 := by
  rw [installation]
  by_cases h : a = 2#u64 <;> simp [h]

def mode (i : K) : Strategy :=
  if i = 0#u64 then .watermarkGC else if i = 1#u64 then .references else .markSweep

structure Sample where
  files : K
  eligible : K
  gaps : K
  pins : K
  bytes : K
  growth : K
  budget : K
  water : K
  count : K
  trace : K

def tick (x : Sample) (a : K) (pending : Option K) : Result (Option (K × K)) := do
  let g ← history_gc.gate x.eligible x.gaps x.pins x.files
  if g = 0#u64 then ok none else
    let p ← history_gc.policy x.files x.bytes x.budget x.growth x.eligible
    let best ← if g = 1#u64 then ok 2#u64 else recommend a x.files x.water x.count x.trace
    let i ← install a best (decide (g = 2#u64 ∨ a = 2#u64)) (decide (pending = some best))
    ok (some (i,p))

-- Retention depends on the policy, budget and early termination of I/O.
-- Regardless of those details, it can only retain additional segments.
def executeTick (decision : Option (K × K)) (now : Nat) (pins chain : List Nat)
    (retain : K → Nat → Bool) (kept : List Segment) : List Segment :=
  match decision with
  | none => kept
  | some (i,p) => collect (mode i) now pins chain (retain p) kept

theorem tick_safe {b : Nat} {full kept : List Segment} (prior : Adaptive b full kept)
    (x : Sample) (a : K) (pending : Option K)
    (now : Nat) (pins chain : List Nat) (retain : K → Nat → Bool)
    (sorted : chain.Pairwise (· > ·)) (live : b ∈ pins)
    (complete : ∀ z ∈ kept, b ≤ z.base → z.base ∈ chain) :
    ∃ decision, tick x a pending = ok decision ∧
      Adaptive b full (executeTick decision now pins chain retain kept) := by
  have total : ∃ d, tick x a pending = ok d := by
    simp only [tick,gate_spec,policy_spec,recommend,cost_spec,winner_spec,bind_ok]
    split <;> [skip; split] <;> simp [installation,bind_ok]
  obtain ⟨d,hd⟩ := total
  refine ⟨d,hd,?_⟩
  cases d with
  | none => exact .defer prior
  | some pair => exact .step prior (mode pair.1) now pins chain (retain pair.2) sorted live complete

def model (x : Sample) (a : K) (pending : Option K) : Option (K × K) :=
  let policy := if x.files > x.budget ∨ x.bytes ≥ 67108864#u64 then 2#u64 else
    if x.growth ≥ 4#u64 ∧ x.eligible > 2#u64 then 1#u64 else 0#u64
  if x.eligible > 0#u64 then
    let best := winner a (score x.water x.files (decide (a = 0#u64)))
      (score x.count x.files (decide (a = 1#u64)))
      (score x.trace x.files (decide (a = 2#u64)))
    some ((if best ≠ a ∧ pending ≠ some best then a else best),policy)
  else if x.gaps > 0#u64 ∧ x.pins > 0#u64 ∧ x.files > 0#u64 then some (2#u64,policy)
  else none

theorem tick_spec (x : Sample) (a : K) (pending : Option K) :
    tick x a pending = ok (model x a pending) := by
  simp only [tick,gate_spec,policy_spec,recommend,cost_spec,winner_spec,bind_ok,model]
  split <;> [skip; split] <;> simp [installation,bind_ok]
  by_cases h : a = 2#u64 <;> simp [h]

theorem budget_bounds (n removed elapsed : K) (lo : 1 ≤ n.val) (hi : n.val ≤ 256) :
    ∃ out, history_gc.budget n removed elapsed = ok out ∧ 1 ≤ out.val ∧ out.val ≤ 256 := by
  obtain ⟨z,h,v⟩ := budget_spec n removed elapsed
  refine ⟨z,h,?_⟩
  split_ifs at v <;> omega

theorem tick_equivalent {b : Nat} {full kept : List Segment} (prior : Adaptive b full kept)
    (x : Sample) (a : K) (pending : Option K)
    (now : Nat) (pins chain : List Nat) (retain : K → Nat → Bool)
    (sorted : chain.Pairwise (· > ·)) (live : b ∈ pins)
    (complete : ∀ z ∈ kept, b ≤ z.base → z.base ∈ chain)
    (s : Values) (t : Trace) (q : Query t) :
    let after := executeTick (model x a pending) now pins chain retain kept
    HistoryValid s (((needed b after).filter (intersects q)).map Segment.rows) t ↔
      Valid s (current s ((needed b full).map Segment.rows)) t := by
  obtain ⟨d,hd,h⟩ := tick_safe prior x a pending now pins chain retain sorted live complete
  rw [tick_spec] at hd
  simp at hd
  subst d
  exact adaptive_iff_scan h s t q

-- Bounds use only the timer invariant, independent of accuracy of the sample.
theorem backoff_bounds (ms top : K) (lo : 250 ≤ ms.val) (capLo : 250 ≤ top.val) :
    ∃ z, history_gc.backoff ms top = ok z ∧ 250 ≤ z.val ∧ z.val ≤ top.val := by
  rw [backoff_spec]
  refine ⟨_, rfl, ?_⟩
  split
  · exact ⟨capLo,le_rfl⟩
  next h =>
    refine ⟨?_,le_of_not_gt h⟩
    simp only [plus,cap,UScalar.ofNatCore_val_eq,Planner.limit]
    omega

theorem delay_bounds (ms removed elapsed eligible bytes growth : K) (lo : 250 ≤ ms.val) :
    ∃ z, history_gc.delay ms removed elapsed eligible bytes growth = ok z ∧
      250 ≤ z.val ∧ z.val ≤ 30000 := by
  rw [delay_spec]
  split
  · rw [← backoff_spec]
    exact backoff_bounds ms 30000#u64 lo (by decide)
  · split <;> exact ⟨_,rfl,by decide⟩

-- Re-evaluating a pending winner immediately installs that mode, including
-- a tie in which the active mode remains best.
theorem repeated_choice (a w r m : K) :
    install a (winner a w r m) true true = ok (winner a w r m) := by
  simp [installation]

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.HistoryGc
