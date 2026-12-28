import HistoryGc

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.HistoryGc
open Aeneas Aeneas.Std Result
open ReplicaCost (K cap plus times addSpec mulSpec)
open Planner (bound limit narrow)
open PersistCollections.BPlusTree.Cow.Sessions (Values)
open PersistCollections.BPlusTree.Cow.Sessions.MVCC
open PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection

theorem cap_eq (x : K) : cap x.val = x := by
  apply UScalar.eq_of_val_eq
  simp only [cap,UScalar.ofNatCore_val_eq,min_eq_right (bound x)]

theorem clip_spec (x : Std.U128) : history_gc.clip x = ok (cap x.val) := by
  unfold history_gc.clip
  split
  next h =>
    have l : limit < x.val := h
    congr 1
    apply UScalar.eq_of_val_eq
    simp only [cap,UScalar.ofNatCore_val_eq,min_eq_left l.le]
    rfl
  next h =>
    have l : x.val ≤ limit := Nat.le_of_not_lt h
    congr 1
    apply UScalar.eq_of_val_eq
    simp only [narrow x l,cap,UScalar.ofNatCore_val_eq,min_eq_right l]

theorem elapsed_spec (ns : Std.U128) :
    history_gc.elapsed ns = ok (cap ns.val,cap (ns.val / 1000)) := by
  obtain ⟨q,h,v⟩ := UScalar.div_spec ns (y := 1000#u128) (by simp)
  change q.val = ns.val / 1000 at v
  simp only [history_gc.elapsed,clip_spec,bind_ok,h,v]

def perFile (us files : K) := cap (us.val ⌈/⌉ max 1 files.val)

theorem per_file_spec (us files : K) :
    history_gc.per_file us files = ok (perFile us files) := by
  unfold history_gc.per_file
  split
  next eq =>
    subst files
    simp [perFile,cap_eq]
  next h =>
    have pos : 0 < files.val := Nat.pos_of_ne_zero (fun z => h (UScalar.eq_of_val_eq z))
    have le : us.val ⌈/⌉ files.val ≤ limit := by
      rw [ceilDiv_le_iff_le_mul pos]
      have := Nat.mul_le_mul pos (bound us)
      simpa using this
    simp only [core.num.U64.div_ceil,UScalar.div_ceil]
    split
    · omega
    congr 1
    apply UScalar.eq_of_val_eq
    simp only [perFile,cap,UScalar.ofNatCore_val_eq,max_eq_right (show 1 ≤ files.val from pos),min_eq_right le]

def ewma (old : Option K) (unit : K) : K :=
  match old with
  | none => unit
  | some x => cap (min limit (x.val * 3 + unit.val) / 4)

theorem smooth_spec (old : Option K) (u : K) :
    history_gc.smooth old u = ok (ewma old u) := by
  cases old with
  | none => rfl
  | some x =>
    obtain ⟨q,h,v⟩ := UScalar.div_spec (plus (times x 3#u64) u) (y := 4#u64) (by simp)
    change q.val = (plus (times x 3#u64) u).val / 4 at v
    simp only [history_gc.smooth,mulSpec,bind_ok,lift,addSpec,h,ewma]
    congr 1
    rw [← cap_eq q,v]
    have val : (plus (times x 3#u64) u).val = min limit (x.val * 3 + u.val) := by
      simp only [plus,times,cap,UScalar.ofNatCore_val_eq]
      omega
    rw [val]

theorem difference_spec (n p : K) :
    history_gc.difference n p = ok (cap (n.val - p.val)) := by
  unfold history_gc.difference
  split
  next h =>
    have le : p.val ≤ n.val := Nat.le_of_lt h
    have hsub := UScalar.sub_spec (x := n) (y := p) le
    cases e : n - p with
    | ret z =>
      rw [e] at hsub
      simp at hsub
      rw [← hsub.1, cap_eq]
    | _ => rw [e] at hsub; simp at hsub
  next h =>
    have le : n.val ≤ p.val := Nat.le_of_not_lt h
    rw [Nat.sub_eq_zero_of_le le]
    rfl

def update (old : Option K) (measured : Bool) (us n : K) : Option K :=
  if measured then some (ewma old (perFile us n)) else old

theorem observe_spec (old : Option K) (measured : Bool) (us n : K) :
    history_gc.observe old measured us n = ok (update old measured us n) := by
  cases measured <;> simp [history_gc.observe,per_file_spec,smooth_spec,update]

def estimate (old : Option K) (i : K) :=
  old.getD (if i = 0#u64 then 10#u64 else if i = 1#u64 then 15#u64 else 40#u64)

theorem estimate_spec (old : Option K) (i : K) :
    history_gc.estimate old i = ok (estimate old i) := by
  cases old <;> simp [history_gc.estimate,estimate]
  split_ifs <;> rfl

-- A single completed sweep, or none when the controller deferred work.
structure Measurement where
  ns : Std.U128
  files : K
  removed : K
  sampled : Option K
  prior : K → Option K

def cell (x : Measurement) (i : K) :=
  update (x.prior i) (decide (x.sampled = some i)) (cap (x.ns.val / 1000)) x.files

def predict (x : Measurement) (i : K) : Result K := do
  let (_,us) ← history_gc.elapsed x.ns
  let updated ← history_gc.observe (x.prior i) (decide (x.sampled = some i)) us x.files
  history_gc.estimate updated i

theorem predict_spec (x : Measurement) (i : K) :
    predict x i = ok (estimate (cell x i) i) := by
  simp only [predict,elapsed_spec,bind_ok,observe_spec,estimate_spec,cell]
  rfl

theorem untouched (x : Measurement) (i : K) (h : x.sampled ≠ some i) :
    cell x i = x.prior i := by simp [cell,update,h]

def forecast (x : Measurement) (next : Sample) : Result Sample := do
  let previous ← history_gc.difference x.files x.removed
  let growth ← history_gc.difference next.files previous
  let w ← predict x 0#u64
  let r ← predict x 1#u64
  let m ← predict x 2#u64
  ok {next with growth := growth, water := w, count := r, trace := m}

def expected (x : Measurement) (next : Sample) : Sample :=
  {next with growth := cap (next.files.val - (x.files.val - x.removed.val))
             water := estimate (cell x 0#u64) 0#u64
             count := estimate (cell x 1#u64) 1#u64
             trace := estimate (cell x 2#u64) 2#u64}

theorem forecast_spec (x : Measurement) (next : Sample) :
    forecast x next = ok (expected x next) := by
  have le : x.files.val - x.removed.val ≤ limit := le_trans (Nat.sub_le _ _) (bound _)
  have eq : (cap (x.files.val - x.removed.val)).val = x.files.val - x.removed.val := by
    simp only [cap,UScalar.ofNatCore_val_eq,min_eq_right le]
  simp only [forecast,difference_spec,bind_ok,predict_spec,expected,eq]

-- The next score for each slot is derived from the actual nanosecond sample.
def rawChoice (x : Measurement) (next : Sample) (a : K) : Result K := do
  let y ← forecast x next
  recommend a y.files y.water y.count y.trace

theorem forecast_optimal (x : Measurement) (next : Sample) (a : K) :
    let y := expected x next
    let w := score y.water y.files (decide (a = 0#u64))
    let r := score y.count y.files (decide (a = 1#u64))
    let m := score y.trace y.files (decide (a = 2#u64))
    ∃ i, rawChoice x next a = ok i ∧ (i = 0#u64 ∨ i = 1#u64 ∨ i = 2#u64) ∧
      price w r m i = min (min w.val r.val) m.val := by
  simp only [rawChoice,forecast_spec,bind_ok]
  exact optimal_recommendation _ _ _ _ _

-- A deferred tick leaves the budget unchanged. A completed sweep uses
-- nanoseconds, while the forecast above independently uses microseconds.
def nextBudget (x : Measurement) (b : K) : Result K := do
  let time ← history_gc.elapsed x.ns
  if x.sampled.isSome then history_gc.budget b x.removed time.1 else ok b

def budgetNat (x : Measurement) (b : K) :=
  if x.sampled.isSome then
    if x.ns.val > 10000000 then max 1 (b.val / 2)
    else if x.removed.val ≥ b.val ∧ x.ns.val < 5000000 then min 256 (b.val+b.val)
    else b.val
  else b.val

theorem next_budget_spec (x : Measurement) (b : K) :
    ∃ k, nextBudget x b = ok k ∧ k.val = budgetNat x b := by
  have hi : cap x.ns.val > 10000000#u64 ↔ x.ns.val > 10000000 := by
    change min limit x.ns.val > 10000000 ↔ _
    unfold limit; omega
  have lo : cap x.ns.val < 5000000#u64 ↔ x.ns.val < 5000000 := by
    change min limit x.ns.val < 5000000 ↔ _
    unfold limit; omega
  have ge : x.removed ≥ b ↔ x.removed.val ≥ b.val := Iff.rfl
  simp only [nextBudget,elapsed_spec,bind_ok,budgetNat]
  split
  · simpa only [hi,lo,ge] using budget_spec b x.removed (cap x.ns.val)
  · exact ⟨b,rfl,rfl⟩

def nextDecision (x : Measurement) (next : Sample) (budget a : K) (pending : Option K) : Result (Option (K × K)) := do
  let b ← nextBudget x budget
  let y ← forecast x next
  tick {y with budget := b} a pending

def nextInput (x : Measurement) (next : Sample) (budget : K) :=
  {expected x next with budget := cap (budgetNat x budget)}

theorem next_decision_spec (x : Measurement) (next : Sample) (budget a : K)
    (pending : Option K) :
    nextDecision x next budget a pending = ok (model (nextInput x next budget) a pending) := by
  obtain ⟨k,h,v⟩ := next_budget_spec x budget
  simp only [nextDecision,h,forecast_spec,bind_ok,tick_spec,nextInput,← v,cap_eq]

theorem forecast_equivalent {b : Nat} {full kept : List Segment}
    (prior : Adaptive b full kept) (x : Measurement) (next : Sample)
    (budget a : K) (pending : Option K) (now : Nat) (pins chain : List Nat)
    (retain : K → Nat → Bool) (sorted : chain.Pairwise (· > ·)) (live : b ∈ pins)
    (complete : ∀ z ∈ kept, b ≤ z.base → z.base ∈ chain)
    (s : Values) (t : Trace) (q : Query t) :
    ∃ d, nextDecision x next budget a pending = ok d ∧
      (HistoryValid s (((needed b (executeTick d now pins chain retain kept)).filter
        (intersects q)).map Segment.rows) t ↔
        Valid s (current s ((needed b full).map Segment.rows)) t) :=
  ⟨_,next_decision_spec x next budget a pending,
    tick_equivalent prior _ a pending now pins chain retain sorted live complete s t q⟩

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.HistoryGc
