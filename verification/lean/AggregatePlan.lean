import AggregationTree

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Planner.AggregatePlan
open FunctionLaws

variable {A S : Type} {m : Reduction A} (h : Hom.Homomorphism m wrappingSum)

def translate (c : Aggregation.Change A) : Incremental.Change A :=
  match c.2 with
  | .insert x => .insert c.1 x
  | .remove => .delete c.1
  | .replace x => .replace c.1 x

theorem edit_rows (xs : List A) (v : UInt64) (i : Nat) (e : Aggregation.Edit A) :
    (Incremental.apply h ⟨xs,v⟩ (translate (i,e))).rows = Aggregation.update e i xs := by
  induction xs generalizing i with
  | nil =>
    cases i <;> cases e <;> simp [translate,Incremental.apply,Incremental.edit,Incremental.publish,Aggregation.update]
  | cons x xs ih =>
    cases i with
    | zero => cases e <;> rfl
    | succ i =>
      specialize ih i
      rw [Aggregation.update,← ih]
      cases e <;> simp [translate,Incremental.apply,Incremental.edit,Incremental.publish]
      all_goals split <;> try rfl
      all_goals cases xs.drop i <;> simp

theorem history_rows (cs : List (Aggregation.Change A)) (s : Incremental.State A) :
    ((cs.map translate).foldl (Incremental.apply h) s).rows = Aggregation.replay s.rows cs := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨i,e⟩ := c
    obtain ⟨xs,v⟩ := s
    rw [List.map_cons,List.foldl_cons,ih,edit_rows]
    rfl

/-- A delta implementation must maintain the exact fold on the very same
    positional edits as the ordered tree, including out-of-bounds no-ops. -/
structure Delta (op : Reduction S) (f : A → S) where
  run : List A → List (Aggregation.Change A) → S
  correct : ∀ xs cs, run xs cs = Aggregation.full op f (Aggregation.replay xs cs)

def inverse : Delta wrappingSum h.apply where
  run xs cs := ((cs.map translate).foldl (Incremental.apply h)
    ⟨xs,(xs.map h.apply).foldl (· + ·) 0⟩).total
  correct xs cs := by
    rw [Incremental.incremental_eq h xs (cs.map translate),history_rows]
    rfl

inductive Path where
  | full | delta | tree
  deriving DecidableEq

structure Costs where
  full : Nat
  delta : Nat
  tree : Nat

def choose (available : Bool) (w : Costs) : Path :=
  if available && decide (w.delta < w.full) then
    if w.tree < w.delta then .tree else .delta
  else if w.tree < w.full then .tree else .full

def allowed (available : Bool) : Path → Prop
  | .delta => available = true
  | _ => True

def work (w : Costs) : Path → Nat
  | .full => w.full
  | .delta => w.delta
  | .tree => w.tree

theorem minimum (b : Bool) (w : Costs) :
    allowed b (choose b w) ∧ ∀ p, allowed b p → work w (choose b w) ≤ work w p := by
  cases b <;> simp [choose] <;> split_ifs <;>
    constructor <;> first | (intro p; cases p <;> simp [allowed,work] <;> omega) | simp [allowed]

variable (op : Reduction S) (f : A → S)
  (pick : Aggregation.Tree A S → Aggregation.Tree A S → Aggregation.Turn)
  (d : Option (Delta op f))

def execute (xs : List A) (cs : List (Aggregation.Change A)) : Path → Option S
  | .full => some (Aggregation.full op f (Aggregation.replay xs cs))
  | .delta => d.map (fun k => k.run xs cs)
  | .tree => some (Aggregation.total op f
      (Aggregation.run op f pick (Aggregation.build op f xs.length xs) cs))

theorem equivalent (xs : List A) (cs : List (Aggregation.Change A)) (path : Path)
    (ok : allowed d.isSome path) :
    execute op f pick d xs cs path = some (Aggregation.full op f (Aggregation.replay xs cs)) := by
  cases path with
  | full => rfl
  | delta =>
    cases d with
    | none => contradiction
    | some k => simp [execute,k.correct]
  | tree =>
    rw [execute,Aggregation.rebuilt_eq,reduce_correct]
    rfl

theorem automatic (xs : List A) (cs : List (Aggregation.Change A)) (w : Costs) :
    execute op f pick d xs cs (choose d.isSome w) =
      some (Aggregation.full op f (Aggregation.replay xs cs)) :=
  equivalent op f pick d xs cs _ (minimum _ _).1

/-- On fixed-length sources, a length-changing request is rejected before
    mutation, hence contributes no edit to the committed history. -/
def accept (fixed : Bool) (c : Aggregation.Change A) : Bool :=
  match c.2 with
  | .replace _ => true
  | _ => !fixed

abbrev Window (A : Type) := Costs × List (Aggregation.Change A)

/-- Each replan sees the current ordered snapshot. The old cached answer
    is never used to construct a new representation. -/
def windows (fixed : Bool) (xs : List A) : List (Window A) → List (Option S)
  | [] => []
  | (w,cs)::rest =>
    let edits := cs.filter (accept fixed)
    execute op f pick d xs edits (choose d.isSome w) ::
      windows fixed (Aggregation.replay xs edits) rest

def fullWindows (fixed : Bool) (xs : List A) : List (Window A) → List (Option S)
  | [] => []
  | (_,cs)::rest =>
    let next := Aggregation.replay xs (cs.filter (accept fixed))
    some (Aggregation.full op f next) :: fullWindows fixed next rest

theorem replanning (fixed : Bool) (xs : List A) (ws : List (Window A)) :
    windows op f pick d fixed xs ws = fullWindows op f fixed xs ws := by
  induction ws generalizing xs with
  | nil => rfl
  | cons w ws ih => cases w; simp [windows,fullWindows,automatic,ih]

theorem all_three (turn : Aggregation.Tree A UInt64 → Aggregation.Tree A UInt64 → Aggregation.Turn)
    (xs : List A) (cs : List (Aggregation.Change A)) (a b : Path) :
    execute wrappingSum h.apply turn (some (inverse h)) xs cs a =
    execute wrappingSum h.apply turn (some (inverse h)) xs cs b := by
  have ok (p : Path) : allowed (some (inverse h)).isSome p := by cases p <;> simp [allowed]
  rw [equivalent _ _ _ _ _ _ a (ok a),equivalent _ _ _ _ _ _ b (ok b)]


structure Controller where
  active : Path
  pending : Option Path

/-- Scores already include migration and saturation. Keep the incumbent
    on ties and require a second consecutive win before switching. -/
def review (b : Bool) (c : Controller) (w : Costs) : Controller :=
  let p := choose b w
  if work w p < work w c.active then
    if c.pending = some p then ⟨p,none⟩ else ⟨c.active,some p⟩
  else ⟨c.active,none⟩

theorem review_safe (b : Bool) (c : Controller) (w : Costs) (ok : allowed b c.active) :
    allowed b (review b c w).active ∧
    ((review b c w).active ≠ c.active →
      work w (review b c w).active < work w c.active) := by
  have best := (minimum b w).1
  unfold review
  dsimp
  split_ifs <;> simp_all

/-- Each step is a window or a read checkpoint inside a window.
    No decision is made at intermediate checkpoints. -/
abbrev Sample (A : Type) := Option Costs × List (Aggregation.Change A)

def adaptive (fixed : Bool) (xs : List A) (c : Controller) : List (Sample A) → List (Option S)
  | [] => []
  | (scores,cs)::rest =>
    let edits := cs.filter (accept fixed)
    let next := scores.elim c (review d.isSome c)
    execute op f pick d xs edits c.active ::
      adaptive fixed (Aggregation.replay xs edits) next rest

def reference (fixed : Bool) (xs : List A) : List (Sample A) → List (Option S)
  | [] => []
  | (_,cs)::rest =>
    let next := Aggregation.replay xs (cs.filter (accept fixed))
    some (Aggregation.full op f next) :: reference fixed next rest

theorem adaptive_eq (fixed : Bool) (xs : List A) (c : Controller)
    (ok : allowed d.isSome c.active) (ws : List (Sample A)) :
    adaptive op f pick d fixed xs c ws = reference op f fixed xs ws := by
  induction ws generalizing xs c with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨scores, cs⟩ := w
    have safe : allowed d.isSome (scores.elim c (review d.isSome c)).active := by
      cases scores with
      | none => exact ok
      | some cost => exact (review_safe _ _ cost ok).1
    simp only [adaptive, reference, equivalent op f pick d _ _ _ ok, ih _ _ safe]

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Planner.AggregatePlan
