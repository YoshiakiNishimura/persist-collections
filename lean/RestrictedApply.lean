import Lean

/-!
# Restricted apply boundary

This is the formal counterpart of `src/restricted_apply.rs` and of the closed
operation language in `src/database.rs`.

`ValidState` is the set of states admitted by `validate`.  `restrictedApply`
is the only constructor for a successor state: it runs one operation from the
declared change language and validates the candidate again before publishing
it.  The theorems below establish closure and lift an operation congruence
from raw candidates to admitted states.
-/

namespace PersistCollections.RestrictedApply

universe u v w

/-- A state together with evidence that it belongs to the admitted set. -/
structure ValidState (State : Type u) (Valid : State → Prop) where
  value : State
  valid : Valid value

/-- The database change language mirrored by Rust's `DatabaseOperation`. -/
inductive DatabaseOperation (Transaction : Type u) (Change : Type v) where
  | begin (transaction : Transaction)
  | change (transaction : Transaction) (change : Change)
  | rollback (transaction : Transaction)
  | commit (transaction : Transaction)

/--
Run a candidate-producing operation and publish only candidates that still
belong to `Valid`.  `invalid` supplies the domain error used when the
postcondition rejects a candidate.
-/
def restrictedApply
    {State : Type u} {Change : Type v} {Error : Type w}
    (Valid : State → Prop) [DecidablePred Valid]
    (rawApply : State → Change → Except Error State)
    (invalid : State → Error)
    (state : ValidState State Valid) (change : Change) :
    Except Error (ValidState State Valid) :=
  match rawApply state.value change with
  | .error error => .error error
  | .ok candidate =>
      if proof : Valid candidate then
        .ok ⟨candidate, proof⟩
      else
        .error (invalid candidate)

/-- Every successfully published successor remains in the admitted set. -/
theorem restrictedApply_closed
    {State : Type u} {Change : Type v} {Error : Type w}
    (Valid : State → Prop) [DecidablePred Valid]
    (rawApply : State → Change → Except Error State)
    (invalid : State → Error)
    (state : ValidState State Valid) (change : Change)
    (next : ValidState State Valid)
    (_applied : restrictedApply Valid rawApply invalid state change = .ok next) :
    Valid next.value := by
  exact next.valid

/-- Congruence for successful results and for rejection as an observation. -/
def OutcomeEquivalent
    {Left : Type u} {Right : Type v} {Error : Type w}
    (Equivalent : Left → Right → Prop) :
    Except Error Left → Except Error Right → Prop
  | .ok left, .ok right => Equivalent left right
  | .error _, .error _ => True
  | _, _ => False

/-- A change is applicable when it produces a successful successor. -/
def Applicable {Error : Type u} {State : Type v} (result : Except Error State) : Prop :=
  ∃ next, result = .ok next

/-- Equivalent outcomes agree on whether the operation is applicable. -/
theorem outcomeEquivalent_applicable
    {Left : Type u} {Right : Type v} {Error : Type w}
    {Equivalent : Left → Right → Prop}
    {left : Except Error Left} {right : Except Error Right}
    (equivalent : OutcomeEquivalent Equivalent left right) :
    Applicable left ↔ Applicable right := by
  cases left <;> cases right <;> simp [OutcomeEquivalent] at equivalent
  · simp [Applicable]
  · simp [Applicable]

/--
If validity and the raw operation respect an equivalence relation, the checked
operation respects it too.  This is the operation-congruence condition at the
public state boundary.
-/
theorem restrictedApply_congruent
    {State : Type u} {Change : Type v} {Error : Type w}
    (Valid : State → Prop) [DecidablePred Valid]
    (Equivalent : State → State → Prop)
    (rawApply : State → Change → Except Error State)
    (invalid : State → Error)
    (valid_respects : ∀ {left right}, Equivalent left right → (Valid left ↔ Valid right))
    (raw_respects : ∀ {left right}, Equivalent left right → ∀ change,
      OutcomeEquivalent Equivalent (rawApply left change) (rawApply right change))
    {left right : ValidState State Valid}
    (states_equivalent : Equivalent left.value right.value)
    (change : Change) :
    OutcomeEquivalent
      (fun nextLeft nextRight => Equivalent nextLeft.value nextRight.value)
      (restrictedApply Valid rawApply invalid left change)
      (restrictedApply Valid rawApply invalid right change) := by
  have raw_equivalent := raw_respects states_equivalent change
  cases left_result : rawApply left.value change with
  | error leftError =>
      cases right_result : rawApply right.value change with
      | error rightError =>
          simp [restrictedApply, left_result, right_result, OutcomeEquivalent]
      | ok candidateRight =>
          simp [left_result, right_result, OutcomeEquivalent] at raw_equivalent
  | ok candidateLeft =>
      cases right_result : rawApply right.value change with
      | error rightError =>
          simp [left_result, right_result, OutcomeEquivalent] at raw_equivalent
      | ok candidateRight =>
          have candidates_equivalent : Equivalent candidateLeft candidateRight := by
            simpa [left_result, right_result, OutcomeEquivalent] using raw_equivalent
          have validity_equivalent := valid_respects candidates_equivalent
          by_cases left_valid : Valid candidateLeft
          · have right_valid : Valid candidateRight := validity_equivalent.mp left_valid
            simp [restrictedApply, left_result, right_result, left_valid, right_valid,
              OutcomeEquivalent, candidates_equivalent]
          · have right_invalid : ¬Valid candidateRight := by
              intro right_valid
              exact left_valid (validity_equivalent.mpr right_valid)
            simp [restrictedApply, left_result, right_result, left_valid, right_invalid,
              OutcomeEquivalent]

/-- Operation congruence implies equal applicability on equivalent states. -/
theorem restrictedApply_applicable_iff
    {State : Type u} {Change : Type v} {Error : Type w}
    (Valid : State → Prop) [DecidablePred Valid]
    (Equivalent : State → State → Prop)
    (rawApply : State → Change → Except Error State)
    (invalid : State → Error)
    (valid_respects : ∀ {left right}, Equivalent left right → (Valid left ↔ Valid right))
    (raw_respects : ∀ {left right}, Equivalent left right → ∀ change,
      OutcomeEquivalent Equivalent (rawApply left change) (rawApply right change))
    {left right : ValidState State Valid}
    (states_equivalent : Equivalent left.value right.value)
    (change : Change) :
    Applicable (restrictedApply Valid rawApply invalid left change) ↔
      Applicable (restrictedApply Valid rawApply invalid right change) := by
  exact outcomeEquivalent_applicable
    (restrictedApply_congruent Valid Equivalent rawApply invalid
      valid_respects raw_respects states_equivalent change)

end PersistCollections.RestrictedApply
