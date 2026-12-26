import AggregatePlan
import IndexMaintenance
import JoinOptimizer

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive
open PersistCollections Planner
open scoped Classical

variable {P Y : Type}

structure Control (P : Type) where
  active : P
  pending : Option P

/-- The domain supplies the current capabilities, independently of historical scores. -/
structure Request (P Y : Type) where
  valid : P → Prop
  best : P
  eligible : valid best
  execute : P → Y
  reference : Y
  correct : ∀ p, valid p → execute p = reference

noncomputable def step (c : Control P) (q : Request P Y) : Control P :=
  if q.valid c.active ∧ q.best ≠ c.active ∧ c.pending ≠ some q.best then
    ⟨c.active,some q.best⟩
  else ⟨q.best,none⟩

theorem safe (c : Control P) (q : Request P Y) : q.valid (step c q).active := by
  unfold step
  split
  · exact ‹_ ∧ _›.1
  · exact q.eligible

noncomputable def run (c : Control P) : List (Request P Y) → List Y
  | [] => []
  | q::qs => q.execute (step c q).active :: run (step c q) qs

theorem trace_eq (c : Control P) (qs : List (Request P Y)) :
    run c qs = qs.map Request.reference := by
  induction qs generalizing c with
  | nil => rfl
  | cons q qs ih => simp only [run, List.map, q.correct _ (safe c q), ih]

open AggregatePlan FunctionLaws in
def aggregate {A S : Type} (op : Reduction S) (f : A → S)
    (pick : Aggregation.Tree A S → Aggregation.Tree A S → Aggregation.Turn)
    (d : Option (Delta op f)) (xs : List A) (cs : List (Aggregation.Change A))
    (w : Costs) : Request Path (Option S) where
  valid := allowed d.isSome
  best := choose d.isSome w
  eligible := (minimum _ _).1
  execute := execute op f pick d xs cs
  reference := some (Aggregation.full op f (Aggregation.replay xs cs))
  correct := equivalent op f pick d xs cs

open IndexMaintenance in
def search {rows : List Row} (p : Predicate) (bounded : ∀ r ∈ rows, r.id ≤ maxId)
    {cache : Cache} (reach : Reach rows cache) (best : HashLookup.Path) :
    Request HashLookup.Path (List Row) where
  valid := fun _ => True
  best := best
  eligible := trivial
  execute := IndexMaintenance.run p bounded cache
  reference := restrict rows p
  correct := fun path _ => correct p bounded reach path

open IndexMaintenance in
def index {rows after : List Row} {cache : Cache} {id : Nat}
    (reach : Reach rows cache) (edit : LocalEdit rows after id)
    (p : Predicate) (bounded : ∀ r ∈ after, r.id ≤ maxId) (path : HashLookup.Path)
    (sync : Bool) (best : Policy) : Request Policy (List Row) where
  valid := fun _ => True
  best := best
  eligible := trivial
  execute := fun policy => IndexMaintenance.run p bounded
    (if sync then flush after (update after cache id policy) else update after cache id policy) path
  reference := restrict after p
  correct := by
    intro policy _
    apply IndexMaintenance.correct
    split
    · exact .sync (.write reach edit policy)
    · exact .write reach edit policy

open JoinPlanning Aeneas Aeneas.Std Result in
def join {K L R : Type} [LinearOrder K] (l : L → K) (r : R → K)
    (xs : List L) (ys : List R) (hash : K → Nat) (h o i : Bool)
    (order : o → sorted l xs ∧ sorted r ys)
    (best : joining.JoinStrategy)
    (gate : joining.choose best true h o i = ok (some best)) :
    Request joining.JoinStrategy (List (L × R)) where
  valid := fun s => joining.choose s true h o i = ok (some s)
  best := best
  eligible := gate
  execute := execute l r xs ys (fun x y => decide (l x = r y)) hash
  reference := Joining.pairs xs ys (fun x y => decide (l x = r y))
  correct := fun _ chosen => equivalent l r xs ys _ hash chosen (fun _ => rfl) order


/-- Scores may be saturated, smoothed, or completely stale. Only the
    independently validated candidate list constrains the decision. -/
structure Estimate where
  cpu : Nat
  memory : Nat
  disk : Nat
  latency : Nat
  sync : Nat

abbrev Objective := Estimate → Nat

def weighted (w x : Estimate) : Nat :=
  w.cpu*x.cpu + w.memory*x.memory + w.disk*x.disk + w.latency*x.latency + w.sync*x.sync

structure Decision (P Y : Type) where
  request : Request P Y
  alternatives : List {p // request.valid p}
  estimate : P → Estimate
  reset : Bool

noncomputable def prefer (score : P → Nat) (old a b : P) : P :=
  if score b < score a ∨ (score b = score a ∧ b = old) then b else a

theorem least (score : P → Nat) (old a : P) (xs : List P) :
    ∀ x ∈ a::xs, score (xs.foldl (prefer score old) a) ≤ score x := by
  induction xs generalizing a with
  | nil => simp
  | cons b bs ih =>
    intro x hx
    simp only [List.foldl_cons]
    have h := ih (prefer score old a b)
    have hb := h _ (List.mem_cons_self)
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · apply Nat.le_trans hb
      unfold prefer
      split <;> omega
    · apply Nat.le_trans hb
      unfold prefer
      split <;> omega
    · exact h x (List.mem_cons_of_mem _ hx)

noncomputable def rescore (c : Control P) (d : Decision P Y) (model : Objective) : Request P Y :=
  let base : {p // d.request.valid p} := ⟨d.request.best,d.request.eligible⟩
  let old := if h : d.request.valid c.active then (⟨c.active,h⟩ : {p // d.request.valid p}) else base
  let winner := d.alternatives.foldl (prefer (fun p => model (d.estimate p.val)) old) base
  { d.request with best := winner.val, eligible := winner.property }

noncomputable def optimize (model : Nat → Objective) (c : Control P) :
    List (Decision P Y) → List Y
  | [] => []
  | d::ds =>
    let q := rescore c d (model 0)
    let next := step (if d.reset then {c with pending := none} else c) q
    q.execute next.active :: optimize (fun i => model (i+1)) next ds

theorem optimize_eq (model : Nat → Objective) (c : Control P) (ds : List (Decision P Y)) :
    optimize model c ds = ds.map (fun d => d.request.reference) := by
  induction ds generalizing c model with
  | nil => rfl
  | cons d ds ih =>
    simp only [optimize,List.map,ih]
    exact congrArg (fun y => y :: ds.map (fun e => e.request.reference))
      ((rescore c d (model 0)).correct _ (safe _ _))

theorem objectives_equal (m n : Nat → Objective) (a b : Control P) (ds : List (Decision P Y)) :
    optimize m a ds = optimize n b ds := by
  rw [optimize_eq, optimize_eq]


/-- Five resource axes. Equal vectors do not dominate one another. -/
def Dominates (x y : Estimate) : Prop :=
  x.cpu ≤ y.cpu ∧ x.memory ≤ y.memory ∧ x.disk ≤ y.disk ∧ x.latency ≤ y.latency ∧
  x.sync ≤ y.sync ∧ (x.cpu < y.cpu ∨ x.memory < y.memory ∨ x.disk < y.disk ∨
    x.latency < y.latency ∨ x.sync < y.sync)

abbrev Budget := Estimate → Prop

def feasible (d : Decision P Y) (b : Budget) (p : P) : Prop :=
  (p = d.request.best ∨ p ∈ d.alternatives.map Subtype.val) ∧ d.request.valid p ∧ b (d.estimate p)

def frontier (d : Decision P Y) (b : Budget) (p : P) : Prop :=
  feasible d b p ∧ ∀ q, feasible d b q → ¬ Dominates (d.estimate q) (d.estimate p)

def mass (x : Estimate) := x.cpu + x.memory + x.disk + x.latency + x.sync

theorem frontier_exists (d : Decision P Y) (b : Budget) :
    (∃ p, frontier d b p) ↔ ∃ p, feasible d b p := by
  constructor
  · rintro ⟨p,h⟩; exact ⟨p,h.1⟩
  · rintro ⟨p,h⟩
    generalize he : mass (d.estimate p) = n
    induction n using Nat.strong_induction_on generalizing p with
    | ind n ih =>
      by_cases good : ∀ q, feasible d b q → ¬ Dominates (d.estimate q) (d.estimate p)
      · exact ⟨p,h,good⟩
      push Not at good
      obtain ⟨q,hq,lt⟩ := good
      exact ih (mass (d.estimate q)) (by unfold mass at *; unfold Dominates at lt; omega) q hq rfl

noncomputable def narrow (d : Decision P Y) (b : Budget)
    (h : ∃ p, frontier d b p) : Decision P Y where
  request := {
    valid := frontier d b
    best := h.choose
    eligible := h.choose_spec
    execute := d.request.execute
    reference := d.request.reference
    correct := fun p hp => d.request.correct p hp.1.2.1 }
  alternatives := (d.request.best :: d.alternatives.map Subtype.val).filterMap
    (fun p => if ok : frontier d b p then some ⟨p,ok⟩ else none)
  estimate := d.estimate
  reset := d.reset

theorem constrained_safe (d : Decision P Y) (b : Budget) (c : Control P) (m : Objective)
    (h : ∃ p, frontier d b p) :
    frontier d b (step c (rescore c (narrow d b h) m)).active :=
  safe c (rescore c (narrow d b h) m)

noncomputable def constrained (m : Nat → Objective) (b : Nat → Budget)
    (c : Control P) : List (Decision P Y) → Option (List Y)
  | [] => some []
  | d::ds =>
    if h : ∃ p, frontier d (b 0) p then
      let q := rescore c (narrow d (b 0) h) (m 0)
      let next := step (if d.reset then {c with pending := none} else c) q
      (constrained (fun i => m (i+1)) (fun i => b (i+1)) next ds).map
        (fun ys => q.execute next.active :: ys)
    else none

theorem constrained_correct (m : Nat → Objective) (b : Nat → Budget)
    (c : Control P) (ds : List (Decision P Y)) (ys : List Y)
    (ok : constrained m b c ds = some ys) :
    ys = ds.map (fun d => d.request.reference) := by
  induction ds generalizing c m b ys with
  | nil => simpa [constrained] using ok.symm
  | cons d ds ih =>
    rw [constrained] at ok
    split at ok
    · rename_i h
      obtain ⟨tail,ht,rfl⟩ := Option.map_eq_some_iff.mp ok
      have ans := (rescore c (narrow d (b 0) h) (m 0)).correct
        _ (safe (if d.reset then {c with pending := none} else c) _)
      rw [ih _ _ _ _ ht,ans]
      rfl
    · contradiction

theorem constraints_equal (m n : Nat → Objective) (b k : Nat → Budget)
    (c e : Control P) (ds : List (Decision P Y)) (xs ys : List Y)
    (x : constrained m b c ds = some xs) (y : constrained n k e ds = some ys) : xs = ys :=
  (constrained_correct _ _ _ _ _ x).trans (constrained_correct _ _ _ _ _ y).symm

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive
