import IndexRecovery

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Composition
open PersistCollections IndexMaintenance
namespace IR
-- Short aliases avoid conflating the two policy types.
abbrev Recovery := IndexRecovery.Policy
abbrev Op := IndexRecovery.Op
end IR
open IndexRecovery (accepted primary recover canonical)

inductive Search where
  | scan | ordered | hash | auto

inductive Stats where
  | absent | histogram | exact

/-- Requested policies. Eligibility is checked on the effective path, not
    by rejecting a request for which a sound fallback exists. -/
structure Config where
  search : Search
  stats : Stats
  maintenance : IndexMaintenance.Policy
  recovery : IR.Recovery

structure Costs where
  histogram : Statistics.Summary
  rangeWork : Nat → Option Nat
  hashWork : Nat → Option Nat

def estimate (rows : List Row) (c : Cache) (p : Predicate) (cost : Costs) :
    Stats → Option Statistics.Estimate
  | .absent => none
  | .histogram => cost.histogram p rows.length
  | .exact => if c.pending.isEmpty then
      some ⟨(rangeRows rows p.bounds).length, (restrict rows p).length⟩ else none

def canHash (c : Cache) (p : Predicate) : Bool :=
  c.pending.isEmpty && (HashLookup.key p).isSome

def preferred (cfg : Config) (cost : Costs) (rows : List Row) (c : Cache)
    (p : Predicate) : HashLookup.Path :=
  match cfg.search with
  | .scan => .scan
  | .ordered => .ordered
  | .hash => .hash
  | .auto =>
    let b := p.bounds
    let upper := min rows.length (b.last + 1 - b.first)
    let full := b.first == 0 && b.last == maxId
    let k := (Statistics.normalize upper full (estimate rows c p cost cfg.stats)).1
    let hw := match c.pending, HashLookup.key p with
      | [], some t => cost.hashWork (rows.filter (fun r => c.index r.id t)).length
      | _, _ => none
    HashLookup.choose rows.length (cost.rangeWork k) hw

def guardPath (c : Cache) (p : Predicate) : HashLookup.Path → HashLookup.Path
  | .hash => if canHash c p then .hash else .scan
  | path => path

def plan (cfg : Config) (cost : Costs) (rows : List Row) (c : Cache) (p : Predicate) :=
  guardPath c p (preferred cfg cost rows c p)

/-- All sources here are valid ordered ID collections. Dirty exact counts
    are unavailable, and even a negative hash lookup requires a clean index. -/
def Compatible (cfg : Config) (cost : Costs) (rows : List Row) (c : Cache) (p : Predicate) :=
  Reach rows c ∧
  (plan cfg cost rows c p = .hash → canHash c p = true) ∧
  (cfg.stats = .exact → c.pending ≠ [] → estimate rows c p cost cfg.stats = none)

theorem compatible (cfg : Config) (cost : Costs) (p : Predicate)
    {rows : List Row} {c : Cache} (h : Reach rows c) :
    Compatible cfg cost rows c p := by
  refine ⟨h, ?_, ?_⟩
  · unfold plan
    cases preferred cfg cost rows c p <;> cases e : canHash c p <;> simp [guardPath,e]
  · intro e dirty
    simp [e,estimate,dirty]

def step (cfg : Config) (next : State) (c : Cache) (op : IR.Op) :=
  let u := update next.rows c (touched op) cfg.maintenance
  match cfg.recovery with
  | .saved => flush next.rows u
  | _ => u

def writes (cfg : Config) (s : State) (c : Cache) : List IR.Op → Option (State × Cache)
  | [] => some (s,c)
  | op :: rest => (PersistCollections.apply s op).bind fun next =>
      writes cfg next (step cfg next c op) rest

theorem writes_primary (cfg : Config) (s : State) (c : Cache) (ops : List IR.Op) :
    (writes cfg s c ops).map Prod.fst = primary s ops := by
  induction ops generalizing s c with
  | nil => rfl
  | cons op rest ih =>
    cases h : PersistCollections.apply s op <;> simp [writes,primary,h,ih]

theorem writes_reach (cfg : Config) (ops : List IR.Op) {s live : State} {c d : Cache}
    (h : Reach s.rows c) (ok : writes cfg s c ops = some (live,d)) : Reach live.rows d := by
  induction ops generalizing s c with
  | nil => simp [writes] at ok; obtain ⟨rfl,rfl⟩ := ok; exact h
  | cons op rest ih =>
    cases a : PersistCollections.apply s op with
    | none => simp [writes,a] at ok
    | some next =>
      have updated := apply_reachable h a cfg.maintenance
      have trace : Reach next.rows (step cfg next c op) := by
        unfold step
        cases cfg.recovery
        · exact .sync updated
        · exact updated
        · exact updated
      exact ih trace (by simpa [writes,a] using ok)

theorem publication_clean {rows : List Row} {c : Cache} (trace : Reach rows c) :
    flush rows c = rebuild rows := by
  have h := flush_safe (IndexMaintenance.invariant trace)
  have eq : (flush rows c).index = snapshot rows := funext fun i => h i (by simp [flush])
  exact congrArg (fun idx => Cache.mk idx []) eq

/-- Physical hash access has no implicit scan fallback. The planner must
    establish its preconditions. The final filter always sees the full p. -/
def execute (rows : List Row) (c : Cache) (p : Predicate) : HashLookup.Path → List Row
  | .scan => restrict rows p
  | .ordered => restrict (rangeRows rows p.bounds) p
  | .hash => match HashLookup.key p with
    | none => []
    | some t => restrict (rows.filter (fun r => c.index r.id t)) p

def query (cfg : Config) (cost : Costs) (p : Predicate) (s : State) (c : Cache) :=
  execute s.rows c p (plan cfg cost s.rows c p)

theorem query_correct {cfg : Config} {cost : Costs} {p : Predicate} {s : State} {c : Cache}
    (valid : s.Valid) (allow : Compatible cfg cost s.rows c p) :
    query cfg cost p s c = restrict s.rows p := by
  unfold query
  cases path : plan cfg cost s.rows c p with
  | scan => rfl
  | ordered => exact range_pushdown s valid p
  | hash =>
    have eligible := allow.2.1 path
    simp [canHash] at eligible
    obtain ⟨clean,found⟩ := eligible
    cases key : HashLookup.key p with
    | none => simp [key] at found
    | some t =>
      simpa [execute,lookup,clean,key] using hash_correct allow.1 p

/-- Publication may finish, disappear, or leave an unrelated readable image.
    A WAL base belongs to the checkpoint, never to the final state. -/
inductive Disk where
  | published
  | interrupted (image : Option Postings)

def image (policy : IR.Recovery) (base live : State) (start last : Cache) :
    Disk → Option Postings
  | .interrupted old => old
  | .published => match policy with
    | .saved => some (flush live.rows last).index
    | .walDelta => some (flush base.rows start).index
    | .rebuildAll => none

/-- The newly published relation itself is correct before any recovery-time
    validation or fallback. This distinguishes a sound writer from a repair. -/
theorem published_image (cfg : Config) {base live : State} {start last : Cache}
    (ops : List IR.Op) (trace : Reach base.rows start)
    (ok : writes cfg base start ops = some (live,last)) :
    image cfg.recovery base live start last .published =
      match cfg.recovery with
      | .saved => some (snapshot live.rows)
      | .walDelta => some (snapshot base.rows)
      | .rebuildAll => none := by
  have finalClean := publication_clean (writes_reach cfg ops trace ok)
  have baseClean := publication_clean trace
  cases cfg.recovery <;> simp [image,finalClean,baseClean,rebuild]

/-- Replay the accepted history as live writes and also via restart. The
    first observation is at the recovered commit boundary, not necessarily
    the last client acknowledgement. None denotes a primary recovery error. -/
noncomputable def observe (cfg reader : Config) (cost nextCost : Costs) (p : Predicate)
    (s : State) (start : Cache) (seq : Nat) (frames : List IndexRecovery.Frame) (disk : Disk) :=
  (accepted seq none frames).bind fun ops =>
    (writes cfg s start ops).bind fun (live,last) =>
      let cache := image cfg.recovery s live start last disk
      (recover s seq frames reader.recovery cache).map fun (next,restored) =>
        (query cfg cost p live last, query reader nextCost p next restored)

def reference (p : Predicate) (s : State) (seq : Nat) (frames : List IndexRecovery.Frame) :=
  ((accepted seq none frames).bind (primary s)).map fun live =>
    (restrict live.rows p, restrict live.rows p)

theorem composition (cfg reader : Config) (cost nextCost : Costs) (p : Predicate)
    {s : State} {start : Cache} (valid : s.Valid) (trace : Reach s.rows start)
    (seq : Nat) (frames : List IndexRecovery.Frame) (disk : Disk) :
    observe cfg reader cost nextCost p s start seq frames disk = reference p s seq frames := by
  unfold observe reference
  cases read : accepted seq none frames with
  | none => rfl
  | some ops =>
    have primaryEq := (writes_primary cfg s start ops).symm
    cases w : writes cfg s start ops with
    | none => simp [w] at primaryEq; simp [w,primaryEq]
    | some pair =>
      obtain ⟨live,last⟩ := pair
      simp [w] at primaryEq
      have v := IndexRecovery.primary_valid ops valid primaryEq
      have before := query_correct v (compatible cfg cost p (writes_reach cfg ops trace w))
      have after := query_correct v (compatible reader nextCost p (.start live.rows))
      simp [w,IndexRecovery.crash_recovery,read,primaryEq,canonical,before,after]

/-- Run recovery directly, including its error path, even when the writer
    crashed before taking an observable in-memory step. -/
noncomputable def restart (reader : Config) (cost : Costs) (p : Predicate)
    (s : State) (seq : Nat) (frames : List IndexRecovery.Frame) (img : Option Postings) :=
  (recover s seq frames reader.recovery img).map fun (live,c) => query reader cost p live c

theorem restart_spec (reader : Config) (cost : Costs) (p : Predicate)
    {s : State} (valid : s.Valid) (seq : Nat) (frames : List IndexRecovery.Frame)
    (img : Option Postings) :
    restart reader cost p s seq frames img =
      ((accepted seq none frames).bind (primary s)).map (fun live => restrict live.rows p) := by
  unfold restart
  rw [IndexRecovery.crash_recovery]
  cases read : accepted seq none frames with
  | none => rfl
  | some ops =>
    cases ok : primary s ops with
    | none => simp [ok]
    | some live =>
      have v := IndexRecovery.primary_valid ops valid ok
      have eq := query_correct v (compatible reader cost p (.start live.rows))
      simp [ok,canonical,eq]

/-- Different checkpoints, costs, sidecars and policies are comparable
    whenever the primary replay has the same outcome (including failure). -/
theorem all_combinations (a b : Config) (ca cb : Costs) (p : Predicate)
    {s t : State} (vs : s.Valid) (vt : t.Valid)
    {n m : Nat} {xs ys : List IndexRecovery.Frame} (ia ib : Option Postings)
    (same : (accepted n none xs).bind (primary s) = (accepted m none ys).bind (primary t)) :
    restart a ca p s n xs ia = restart b cb p t m ys ib := by
  rw [restart_spec a ca p vs, restart_spec b cb p vt, same]

theorem torn_equivalent (writer reader : Config) (ca cb : Costs) (p : Predicate)
    {s : State} {c : Cache} (valid : s.Valid) (trace : Reach s.rows c)
    (seq : Nat) (frames : List IndexRecovery.Frame) (disk : Disk) :
    observe writer reader ca cb p s c seq (frames ++ [.torn]) disk =
      reference p s seq frames := by
  rw [composition writer reader ca cb p valid trace]
  simp only [reference, IndexRecovery.torn_tail]

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Composition
