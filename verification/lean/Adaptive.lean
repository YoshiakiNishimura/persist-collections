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

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive
