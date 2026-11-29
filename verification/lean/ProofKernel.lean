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

end PersistCollectionsProofKernel
