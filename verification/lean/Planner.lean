import Persistence

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Planner
open PersistCollections Aeneas Aeneas.Std Result
open IndexMaintenance (Cache)

def backend : Persistence.Backend → planner.Persistence
  | .snapshot => .Snapshot
  | .wal => .Wal
  | .cow => .CowBTree

def recovery : IndexRecovery.Policy → planner.IndexRecovery
  | .saved => .Saved
  | .rebuildAll => .Rebuild
  | .walDelta => .WalDelta

def supported (b : Persistence.Backend) (r : IndexRecovery.Policy) : Prop :=
  r = .walDelta → b = .wal

theorem validate_iff (b : Persistence.Backend) (r : IndexRecovery.Policy) :
    planner.recovery_allowed (backend b) (recovery r) = ok true ↔ supported b r := by
  cases b <;> cases r <;> simp [backend,recovery,planner.recovery_allowed,supported]

def ordered (a : planner.Addressing) (o : planner.IterationOrder) : Prop :=
  (a = .UniqueKey ∧ o = .AscendingKey) ∨ ((∃ k, a = .UniqueId k) ∧ o = .AscendingId)

theorem ordered_iff (a : planner.Addressing) (o : planner.IterationOrder) :
    planner.ordered_allowed a o = ok true ↔ ordered a o := by
  cases a <;> cases o <;> simp [planner.ordered_allowed,ordered]

def stats : Composition.Stats → planner.StatisticsMode
  | .absent => .None
  | .histogram => .Histogram
  | .exact => .Exact

def effective (c : Cache) (s : Composition.Stats) :=
  match s with
  | .exact => if c.pending.isEmpty then Composition.Stats.exact else .absent
  | other => other

theorem stats_spec (c : Cache) (s : Composition.Stats) :
    planner.effective_statistics (stats s) (!c.pending.isEmpty) = ok (stats (effective c s)) := by
  cases s <;> cases h : c.pending.isEmpty <;> simp [planner.effective_statistics,stats,effective,h]

theorem estimate_spec (rows : List Row) (c : Cache) (p : Predicate)
    (cost : Composition.Costs) (s : Composition.Stats) :
    Composition.estimate rows c p cost (effective c s) = Composition.estimate rows c p cost s := by
  cases s <;> cases h : c.pending.isEmpty <;> simp [Composition.estimate,effective,h]

theorem hash_spec (c : Cache) (p : Predicate) :
    planner.hash_allowed (HashLookup.key p).isSome (!c.pending.isEmpty) =
      ok (Composition.canHash c p) := by
  unfold Composition.canHash
  cases (HashLookup.key p).isSome <;> cases c.pending.isEmpty <;> rfl

theorem reason_iff (eq dirty indexed : Bool) :
    planner.hash_reason eq dirty indexed = ok none ↔
      eq = true ∧ dirty = false ∧ indexed = true := by
  cases eq <;> cases dirty <;> cases indexed <;> simp [planner.hash_reason]

def number (n : Std.U64) := n.val
def amount (opt : Option Std.U64) := opt.map number

theorem count_spec (upper : Std.U64) (full : Bool) (hint : Option Std.U64) (hits : Nat) :
    (do let k ← planner.candidate_count upper full hint; ok k.val) =
    ok (Statistics.normalize upper.val full
        (hint.map fun n => ⟨n.val,hits⟩)).1 := by
  cases hint with
  | none => simp [planner.candidate_count,Statistics.normalize]
  | some n =>
    cases full <;> simp [planner.candidate_count,Statistics.normalize]
    split <;> simp_all; omega

def request : Composition.Search → planner.SearchMode
  | .auto => .Auto
  | .scan => .FullScan
  | .ordered => .OrderedRange
  | .hash => .HashLookup

def encode : HashLookup.Path → planner.AccessPath
  | .scan => .FullScan
  | .ordered => .OrderedRange
  | .hash => .HashLookup

def enabled (h : Option Std.U64) (eq dirty : Bool) :=
  if eq && !dirty then h else none

theorem auto_spec (n : Std.U64) (r h : Option Std.U64) (eq dirty : Bool) :
    planner.choose_path .Auto n r h eq dirty =
      ok (encode (HashLookup.choose n.val (amount r) (amount (enabled h eq dirty)))) := by
  unfold planner.choose_path
  have gate : planner.hash_allowed eq dirty = ok (eq && !dirty) := by
    cases eq <;> cases dirty <;> rfl
  simp only [gate,bind_ok]
  unfold enabled
  cases g : (eq && !dirty) <;> cases r <;> cases h <;>
    simp [amount,number,HashLookup.choose,lt_min_iff, ite_and] <;>
    (try split_ifs) <;> simp_all only [ite_true,ite_false] <;> rfl

theorem manual_hash (n : Std.U64) (r h : Option Std.U64) (eq dirty : Bool) :
    planner.choose_path .HashLookup n r h eq dirty =
      ok (if eq && !dirty && h.isSome then planner.AccessPath.HashLookup else .FullScan) := by
  cases eq <;> cases dirty <;> cases h <;> simp [planner.choose_path,planner.hash_allowed]

/-- Cost functions in Composition take normalized candidate counts, and
    may include backend-specific seeks, saturation and buffering costs. -/
def rangeInput (cfg : Composition.Config) (cost : Composition.Costs) (rows : List Row)
    (c : Cache) (p : Predicate) :=
  let b := p.bounds
  let upper := min rows.length (b.last + 1 - b.first)
  let full := b.first == 0 && b.last == maxId
  (Statistics.normalize upper full (Composition.estimate rows c p cost cfg.stats)).1

def hashInput (cost : Composition.Costs) (rows : List Row) (c : Cache) (p : Predicate) :=
  match c.pending, HashLookup.key p with
  | [], some t => cost.hashWork (rows.filter (fun (r : Row) => c.index r.id t)).length
  | _, _ => none

/-- Interface to the unextracted collection and cost evaluator. No assumption
    mentions the selected path. A clean RecordStore has a posting length even
    for a miss. Generic collections without an index use manual_hash above. -/
structure Inputs (cfg : Composition.Config) (cost : Composition.Costs)
    (rows : List Row) (c : Cache) (p : Predicate)
    (n : Std.U64) (r h : Option Std.U64) : Prop where
  scan : n.val = rows.length
  range : amount r = cost.rangeWork (rangeInput cfg cost rows c p)
  hash : amount h = hashInput cost rows c p
  available : Composition.canHash c p = true → h.isSome = true

private theorem guarded (rows : List Row) (c : Cache) (p : Predicate)
    (cost : Composition.Costs) (r : Option Nat) :
    Composition.guardPath c p (HashLookup.choose rows.length r (hashInput cost rows c p)) =
      HashLookup.choose rows.length r (hashInput cost rows c p) := by
  cases gate : Composition.canHash c p with
  | true =>
    cases HashLookup.choose rows.length r (hashInput cost rows c p) <;>
      simp [Composition.guardPath,gate]
  | false =>
    have miss : hashInput cost rows c p = none := by
      unfold Composition.canHash at gate
      cases a : c.pending <;> cases b : HashLookup.key p <;> simp_all [hashInput]
    rw [miss]
    simp [HashLookup.choose,lt_min_iff]
    split <;> rfl

variable {cfg : Composition.Config} {cost : Composition.Costs}
    {rows : List Row} {c : Cache} {p : Predicate} {n : Std.U64} {r h : Option Std.U64}

theorem extracted_plan (input : Inputs cfg cost rows c p n r h) :
    planner.choose_path (request cfg.search) n r h
      (HashLookup.key p).isSome (!c.pending.isEmpty) =
      ok (encode (Composition.plan cfg cost rows c p)) := by
  have gate : ((HashLookup.key p).isSome && !(!c.pending.isEmpty)) = Composition.canHash c p := by
    simp [Composition.canHash,Bool.and_comm]
  cases mode : cfg.search with
  | scan | ordered =>
    simp [request,planner.choose_path,planner.hash_allowed,Composition.plan,
      Composition.preferred,mode,Composition.guardPath,encode]
    split <;> simp
    split <;> simp
  | hash =>
    rw [request,manual_hash,gate]
    cases g : Composition.canHash c p with
    | false => simp [Composition.plan,Composition.preferred,mode,Composition.guardPath,g,encode]
    | true => simp [Composition.plan,Composition.preferred,mode,Composition.guardPath,g,encode,
        input.available g]
  | auto =>
    rw [request,auto_spec]
    have mask : enabled h (HashLookup.key p).isSome (!c.pending.isEmpty) = h := by
      unfold enabled
      rw [gate]
      cases g : Composition.canHash c p with
      | true => rfl
      | false =>
        have miss := input.hash
        unfold Composition.canHash at g
        cases a : c.pending <;> cases b : HashLookup.key p <;> cases h <;>
          simp_all [amount,hashInput]
    rw [mask,input.scan,input.range,input.hash,← guarded rows c p cost]
    unfold Composition.plan Composition.preferred
    rw [mode]
    rfl

/-- The scalar hint represents the count returned by the chosen provider.
    The upper bound and complete-domain flag come from the interval adapter. -/
theorem normalized_input (upper : Std.U64) (hint : Option Std.U64)
    (bound : upper.val = min rows.length (p.bounds.last + 1 - p.bounds.first))
    (observed : amount hint = (Composition.estimate rows c p cost
      (effective c cfg.stats)).map Statistics.Estimate.candidates) :
    (do let k ← planner.candidate_count upper
          (p.bounds.first == 0 && p.bounds.last == maxId) hint
        ok k.val) = ok (rangeInput cfg cost rows c p) := by
  rw [estimate_spec] at observed
  simp only [rangeInput, ← bound]
  cases e : Composition.estimate rows c p cost cfg.stats with
  | none =>
    rw [e] at observed
    cases hint with
    | none => simp [planner.candidate_count,Statistics.normalize]
    | some => contradiction
  | some estimate =>
    rw [e] at observed
    cases hint with
    | none => contradiction
    | some value =>
      obtain ⟨k,hits⟩ := estimate
      simp [amount,number] at observed
      subst k
      exact count_spec upper _ (some value) hits

def decode : planner.AccessPath → HashLookup.Path
  | .FullScan => .scan
  | .OrderedRange => .ordered
  | .HashLookup => .hash

theorem decode_encode (path : HashLookup.Path) : decode (encode path) = path := by
  cases path <;> rfl

/-- Run the actual extracted decision, then interpret its path with the
    same execution semantics used by the integrated persistence proof. -/
def dispatch (cfg : Composition.Config) (rows : List Row) (c : Cache) (p : Predicate)
    (n : Std.U64) (r h : Option Std.U64) : Result (List Row) := do
  let path ← planner.choose_path (request cfg.search) n r h
    (HashLookup.key p).isSome (!c.pending.isEmpty)
  ok (Composition.execute rows c p (decode path))

theorem dispatch_eq {s : State} (input : Inputs cfg cost s.rows c p n r h) :
    dispatch cfg s.rows c p n r h = ok (Composition.query cfg cost p s c) := by
  unfold dispatch
  rw [extracted_plan input,bind_ok,decode_encode]
  rfl

theorem after_restart {s : State} {out : List Row} {b : Persistence.Backend}
    (read : Persistence.Reads p b s out) (trace : IndexMaintenance.Reach s.rows c)
    (input : Inputs cfg cost s.rows c p n r h) :
    (planner.recovery_allowed (backend b) (recovery cfg.recovery) = ok true ∧
      dispatch cfg s.rows c p n r h = ok out) ↔ supported b cfg.recovery := by
  rw [validate_iff,dispatch_eq input,Persistence.composed read cfg cost trace]
  simp

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Planner
