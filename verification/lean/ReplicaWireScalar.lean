import Aeneas
import Generated.Funs
namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result
namespace HeldRoot.Reopened.ReceiptWire

theorem splitSpec (n : Std.U64) :
    replica.receipt_split n ⦃ p => p.1.val = n.val % 256 ∧ p.2.val = n.val / 256 ⦄ := by
  unfold replica.receipt_split
  step
  step
  step
  scalar_tac

theorem prependSpec (b : Std.U8) (higher : Std.U64) (fit : higher.val < 2^56) :
    replica.receipt_prepend b higher ⦃ p =>
      ∃ n, p = some n ∧ n.val = b.val + 256 * higher.val ⦄ := by
  unfold replica.receipt_prepend
  step
  split
  · change i.val = 72057594037927935 at i_post
    scalar_tac
  · step
    step
    step
    refine ⟨_,rfl,?_⟩
    scalar_tac

theorem tagSpec (b : Std.U8) (tail : Std.Usize) (full : Bool) :
    replica.receipt_tag b tail full = ok
      (if b = 255#u8 ∧ tail.val = 0 then some b
       else if full then none
       else if b = 0#u8 ∨ (b = 1#u8 ∧ 8 ≤ tail.val) then some b else none) := by
  unfold replica.receipt_tag
  split_ifs <;> first | rfl | scalar_tac

theorem splitExact (n : Std.U64) :
    ∃ b h, replica.receipt_split n = ok (b,h) ∧ b.val = n.val % 256 ∧ h.val = n.val / 256 := by
  have spec := splitSpec n
  cases e : replica.receipt_split n <;> simp_all
  exact ⟨_,_,rfl,spec⟩

theorem prependExact (b : Std.U8) (higher : Std.U64) (fit : higher.val < 2^56) :
    ∃ n, replica.receipt_prepend b higher = ok (some n) ∧ n.val = b.val + 256 * higher.val := by
  have spec := prependSpec b higher fit
  cases e : replica.receipt_prepend b higher <;> simp_all

theorem prependOverflow (b : Std.U8) (higher : Std.U64) (big : 2^56 ≤ higher.val) :
    replica.receipt_prepend b higher = ok none := by
  have spec : replica.receipt_prepend b higher ⦃ p => p = none ⦄ := by
    unfold replica.receipt_prepend
    step
    split
    · simp
    · change i.val = 72057594037927935 at i_post
      scalar_tac
  cases e : replica.receipt_prepend b higher <;> simp_all

end HeldRoot.Reopened.ReceiptWire
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
