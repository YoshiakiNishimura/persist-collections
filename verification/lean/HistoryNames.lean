import HistoryPins
import ReplicaDecimal

namespace PersistCollectionsProofKernel.HistoryNames
open Aeneas Aeneas.Std Result
open Maintenance.Allocator.Mutation.Recursive
open Planner Planner.Folding ReplicaDecimal HistoryPins
open scoped Classical

def canonical (xs : List Std.U8) (g : K) : Prop :=
  0 < xs.length ∧ xs.length ≤ 20 ∧
  (xs.length = 1 ∨ (xs.headD 0#u8).val ≠ 48) ∧
  (∀ x ∈ xs, legal x) ∧ evalDigits xs 0 = g.val

theorem decoded (xs : List Std.U8) (g : K) :
    folding.fold source
      replica.DecimalDigit.Insts.Persist_collections_proof_kernelFoldingStepU8OptionU64
      xs (some 0#u64) () = ok (some g) ↔
    (∀ x ∈ xs, legal x) ∧ evalDigits xs 0 = g.val := by
  rw [Planner.Folding.run
    replica.DecimalDigit.Insts.Persist_collections_proof_kernelFoldingStepU8OptionU64
    () advance digitStep xs (some 0#u64)]
  have f : xs.foldl advance (some 0#u64) = _ := foldChecked xs 0
  rw [f]
  have bound := Planner.bound g
  by_cases small : evalDigits xs 0 ≤ limit
  · simp only [checked,ite_eq_left small]
    split_ifs <;> simp_all; grind [UScalar.eq_of_val_eq,checked_val]
  · simp [checked,small,show evalDigits xs 0 ≠ g.val by omega]

theorem recognized (digits : Slice Std.U8) (g : K) :
    history_gc.history_number source digits.val digits.len (digits.val.headD 0#u8) =
      ok (some g) ↔ canonical digits.val g := by
  have zero : digits.len = 0#usize ↔ digits.val.length = 0 :=
    ⟨fun h => congrArg UScalar.val h, by intro h; apply UScalar.eq_of_val_eq; exact h⟩
  have one : digits.len = 1#usize ↔ digits.val.length = 1 :=
    ⟨fun h => congrArg UScalar.val h, by intro h; apply UScalar.eq_of_val_eq; exact h⟩
  have large : digits.len > 20#usize ↔ digits.val.length > 20 := Iff.rfl
  simp [-List.length_eq_zero_iff,history_gc.history_number,canonical,zero,one,large]
  split_ifs <;> simp_all [-List.length_eq_zero_iff,decoded]; grind

-- Each successful file probe is paired with the bytes before the first dot.
theorem named_membership {xs pins o} (scan : Scan xs pins o)
    (names : List (Slice Std.U8 × Bool))
    (observed : ∀ w : K, (w,false) ∈ xs ↔ ∃ d : Slice Std.U8,
      (d,false) ∈ names ∧ history_gc.history_number source d.val d.len
        (d.val.headD 0#u8) = ok (some w)) (g : K) :
    g.val ∈ pins ↔ ∃ d : Slice Std.U8, (d,false) ∈ names ∧ canonical d.val g := by
  rw [membership scan, observed]
  simp only [recognized]

end PersistCollectionsProofKernel.HistoryNames
