import Generated.Funs

namespace PersistCollectionsProofKernel

open Aeneas Aeneas.Std Result

/-- The extracted Rust validity test is exactly the generation order. -/
theorem candidate_generation_valid_spec (root candidate : Std.U64) :
    candidate_generation_valid root candidate =
      ok (decide (candidate.val ≤ root.val)) := by
  rfl

/-- A candidate from a future ROOT is rejected by the extracted Rust code. -/
theorem committed_generation_rejects_future
    (root candidate : Std.U64) (future : candidate.val > root.val) :
    committed_generation root candidate =
      ok (core.result.Result.Err GenerationError.CandidateNewerThanRoot) := by
  simp [committed_generation, future]

/-- A candidate from an older ROOT is rejected by the extracted Rust code. -/
theorem committed_generation_rejects_stale
    (root candidate : Std.U64) (stale : candidate.val < root.val) :
    committed_generation root candidate =
      ok (core.result.Result.Err GenerationError.StaleCandidate) := by
  have candidateLeRoot : candidate.val ≤ root.val := Nat.le_of_lt stale
  simp [committed_generation, stale, candidateLeRoot]

/-- Division by zero is represented explicitly by the extracted cost kernel. -/
theorem ceil_div_zero (numerator : Std.U64) :
    ceil_div numerator 0#u64 = ok none := by
  simp [ceil_div]

/-- If every affected rule passes and every unaffected rule remains valid,
    differential validation implies full validation. -/
theorem incremental_constraint_sound
    (affected : Bool)
    (deltaValid : incremental_constraint_valid affected = ok true) :
    full_constraint_valid affected true = ok true := by
  simpa [incremental_constraint_valid, full_constraint_valid] using deltaValid

/-- If full validation passes while unaffected rules remain valid, checking the
    affected rules cannot reject the candidate. -/
theorem incremental_constraint_complete
    (affected : Bool)
    (fullValid : full_constraint_valid affected true = ok true) :
    incremental_constraint_valid affected = ok true := by
  cases affected <;>
    simp [incremental_constraint_valid, full_constraint_valid] at fullValid ⊢

/-- The two decisions are extensionally equal under the dependency rule used
    by the Rust projection: unchanged rules retain their valid observation. -/
theorem incremental_constraint_iff_full (affected : Bool) :
    incremental_constraint_valid affected =
      full_constraint_valid affected true := by
  cases affected <;> rfl

end PersistCollectionsProofKernel
