import Homomorphism

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Planner.Incremental
open FunctionLaws Hom

variable {A : Type} {m : Reduction A} (h : Homomorphism m wrappingSum)

/-- The full reference first folds the source, then applies its homomorphism. -/
def full (xs : List A) := h.apply (xs.foldl m.op m.unit)

theorem build (xs : List A) :
    (xs.map h.apply).foldl (· + ·) 0 = full h xs :=
  (interchange h xs).symm

def contribution (old : Option A) : UInt64 := (old.map h.apply).getD 0

theorem full_append (xs ys : List A) :
    full h (xs ++ ys) = full h xs + full h ys := by
  unfold full
  rw [← blocks, h.combine]
  rfl

theorem single (x : Option A) : full h x.toList = contribution h x := by
  cases x with
  | none => exact h.unit
  | some x => simp [full,contribution,m.left]

theorem move_term (a b c : UInt64) : a + b + c = a + c + b := by
  rw [UInt64.add_assoc,UInt64.add_comm b c,← UInt64.add_assoc]

/-- A change at any position. Commutativity is needed only in the target. -/
theorem splice (before after : List A) (old new : Option A) :
    full h (before ++ old.toList ++ after) - contribution h old + contribution h new =
    full h (before ++ new.toList ++ after) := by
  simp only [full_append, single]
  rw [move_term _ (contribution h old),UInt64.add_sub_cancel,
      move_term _ (full h after)]

structure State (A : Type) where
  rows : List A
  total : UInt64

/-- ID/key lookup is abstracted to a position in traversal order.
    A failed source validation or a no-op can be represented by reject. -/
inductive Change (A : Type) where
  | insert (pos : Nat) (value : A)
  | delete (pos : Nat)
  | replace (pos : Nat) (value : A)
  | reject

def publish (s : State A) (pre post : List A) (old new : Option A) : State A :=
  ⟨pre ++ new.toList ++ post,s.total - contribution h old + contribution h new⟩

def edit (s : State A) (i : Nat) (remove : Bool) (new : Option A) : State A :=
  if i > s.rows.length then s
  else if remove then
    match s.rows.drop i with
    | [] => s
    | x::tail => publish h s (s.rows.take i) tail (some x) new
  else publish h s (s.rows.take i) (s.rows.drop i) none new

def apply (s : State A) : Change A → State A
  | .insert i x => edit h s i false (some x)
  | .delete i => edit h s i true none
  | .replace i x => edit h s i true (some x)
  | .reject => s

def valid (s : State A) := s.total = full h s.rows

theorem publish_ok (s : State A) (ok : valid h s) (pre post : List A) (old new : Option A)
    (actual : pre ++ old.toList ++ post = s.rows) :
    valid h (publish h s pre post old new) := by
  unfold valid at *
  simp only [publish,ok,← actual]
  exact splice h pre post old new

theorem edit_ok (s : State A) (ok : valid h s) (i : Nat) (remove : Bool) (new : Option A) :
    valid h (edit h s i remove new) := by
  unfold edit
  split
  · exact ok
  split
  · cases tail : s.rows.drop i with
    | nil => exact ok
    | cons x rest =>
      apply publish_ok h s ok
      simpa [tail] using List.take_append_drop i s.rows
  · apply publish_ok h s ok
    simp

theorem step (s : State A) (ok : valid h s) (c : Change A) : valid h (apply h s c) := by
  cases c <;> first | exact ok | exact edit_ok h s ok _ _ _

theorem history (cs : List (Change A)) (s : State A) (ok : valid h s) :
    valid h (cs.foldl (apply h) s) := by
  induction cs generalizing s with
  | nil => exact ok
  | cons c cs ih => exact ih _ (step h s ok c)

theorem incremental_eq (xs : List A) (cs : List (Change A)) :
    let final := cs.foldl (apply h) ⟨xs,(xs.map h.apply).foldl (· + ·) 0⟩
    final.total = (final.rows.map h.apply).foldl (· + ·) 0 := by
  dsimp only
  have ok := history h cs ⟨xs,(xs.map h.apply).foldl (· + ·) 0⟩ (build h xs)
  simpa only [valid,build] using ok


/-- The same answer as rebuilding the final snapshot through either
    physical map/fold order of the preceding optimizer. -/
theorem agrees_with_optimizer (xs : List A) (cs : List (Change A)) (order : Hom.Order) :
    let final := cs.foldl (apply h) ⟨xs,(xs.map h.apply).foldl (· + ·) 0⟩
    final.total = Hom.optimized h final.rows order := by
  dsimp only
  rw [Hom.any_schedule h _ order .mapFirst]
  exact incremental_eq h xs cs

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Planner.Incremental
