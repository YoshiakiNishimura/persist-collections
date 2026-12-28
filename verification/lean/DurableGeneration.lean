import ProofKernel

namespace PersistCollectionsProofKernel
open Aeneas Aeneas.Std Result

/-- A durable tree writer calls this extracted guard under the exclusive lock.
A successful generation is exactly the non-wrapping successor. -/
theorem durable_success (root candidate next : Std.U64) :
    committed_generation root candidate = ok (.Ok next) ↔
      candidate.val = root.val ∧ next.val = root.val + 1 := by
  have spec := U64.checked_add_bv_spec root 1#u64
  have upper := U64.le_max next
  by_cases same : candidate.val = root.val
  · have eq : candidate = root := UScalar.eq_of_val_eq same
    subst candidate
    cases hit : U64.checked_add root 1#u64 with
    | none =>
      rw [hit] at spec
      change U64.max < root.val + 1 at spec
      rw [U64.max_eq] at spec
      simp [committed_generation,lift,hit,core.option.Option.ok_or]
      omega
    | some z =>
      rw [hit] at spec
      have add : z.val = root.val + 1 := spec.2.1
      simp [committed_generation,lift,hit,core.option.Option.ok_or]
      constructor
      · intro eq
        subst next
        exact add
      · intro h
        exact UScalar.eq_of_val_eq (add.trans h.symm)
  · rcases Nat.lt_or_gt_of_ne same with lt|gt
    · simp [committed_generation_rejects_stale root candidate lt,same]
    · simp [committed_generation_rejects_future root candidate gt,same]

theorem durable_overflow (root : Std.U64) (full : root.val = U64.max) :
    committed_generation root root = ok (.Err GenerationError.RootOverflow) := by
  have spec := U64.checked_add_bv_spec root 1#u64
  cases hit : U64.checked_add root 1#u64 with
  | some z =>
    rw [hit] at spec
    have h : root.val + 1 ≤ U64.max := spec.1
    omega
  | none => simp [committed_generation,lift,hit,core.option.Option.ok_or]

theorem durable_second_writer (root candidate next : Std.U64)
    (won : committed_generation root candidate = ok (.Ok next)) :
    committed_generation next candidate = ok (.Err GenerationError.StaleCandidate) := by
  have h := (durable_success root candidate next).mp won
  exact committed_generation_rejects_stale _ _ (by omega)
end PersistCollectionsProofKernel
