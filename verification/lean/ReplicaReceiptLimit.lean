import ReplicaReceiptCommand
namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage
open Adaptive.TypedGraph
open ReplicationUnits (Edit Data literal header)
open Planner.Folding (source)
open scoped Classical
noncomputable section
open Adaptive.TypedGraph.AdaptiveReplication
open PersistCollections RepeatedRecoveryCTL RecoveryCTL.Mode
open MigrationCTL (Side engine)
open Replication (chosen bundle)
open ReplicaName ReplicaNamespace ReplicaAdapter ReplicaPipeline

open ReplicaDecimal
namespace HeldRoot

namespace Reopened
variable {diff : Bool}

namespace ReceiptWire
open Planner (limit bound)

def slotWidth : Option Word → Std.Usize
  | none => 1#usize
  | some _ => 9#usize

theorem spend (budget width : Std.Usize) (room : width.val ≤ budget.val) :
    ∃ k, budget - width = ok k ∧ k.val + width.val = budget.val := by
  have spec : budget - width ⦃ k => k.val + width.val = budget.val ⦄ := by
    step
    scalar_tac
  cases e : budget - width <;> simp_all

theorem fitsLoop (xs : List (Option Word)) (s : SlotSlice) (eq : s.val = xs) (b : Std.Usize) :
    replica.receipt_fits_loop s b = ok (decide ((encode xs).length ≤ b.val)) := by
  induction xs generalizing s b with
  | nil =>
    unfold replica.receipt_fits_loop
    rw [loop]
    simp [replica.receipt_fits_loop.body,core.slice.Slice.is_empty,eq,encode,body]
  | cons x xs ih =>
    have size : (encode (x::xs)).length = (encode xs).length + (slotWidth x).val := by
      cases x <;> simp [encode,body,digitLength,slotWidth]; omega
    unfold replica.receipt_fits_loop
    rw [loop]
    by_cases small : b < slotWidth x
    · have step : replica.receipt_fits_loop.body s b = ok (.done false) := by
        cases x <;> simp [slotWidth] at small <;>
          simp [replica.receipt_fits_loop.body,core.slice.Slice.is_empty,eq,Slice.index_usize,small]
      have short : ¬ (encode (x::xs)).length ≤ b.val := by rw [size]; scalar_tac
      simp [step,short]
    · obtain ⟨k,sub,rem⟩ := spend b (slotWidth x) (by scalar_tac)
      have step : replica.receipt_fits_loop.body s b = ok (.cont (s.drop 1#usize,k)) := by
        cases x <;> simp only [slotWidth] at small sub <;>
          simp [replica.receipt_fits_loop.body,core.slice.Slice.is_empty,eq,Slice.index_usize,
            core.slice.index.SliceIndexRangeFromUsizeSlice.index,sub] <;> scalar_tac
      have iff : (encode (x::xs)).length ≤ b.val ↔ (encode xs).length ≤ k.val := by omega
      simp [step,iff]
      exact ih _ (by simp [eq]) k

theorem boundedExact (s : SlotSlice) (b : Std.Usize) :
    replica.encode_receipts_bounded s b =
      if (encode s.val).length ≤ b.val then do
        let v ← replica.encode_receipts s
        ok (some v)
      else ok none := by
  unfold replica.encode_receipts_bounded replica.receipt_fits
  rw [fitsLoop _ _ rfl]
  split <;> simp_all

theorem boundedBytes (s : SlotSlice) (b : Std.Usize) :
    ∃ result, replica.encode_receipts_bounded s b = ok result ∧
      result.map (fun out => out.val) =
        if (encode s.val).length ≤ b.val then some (encode s.val) else none := by
  rw [boundedExact]
  split
  · rename_i h
    obtain ⟨v,write,bytes⟩ := encodeExact s (h.trans (by scalar_tac))
    exact ⟨some v,by simp [write],by simp [bytes]⟩
  · exact ⟨none,rfl,rfl⟩

def boundedSave (old : SlotsOut) (slots : SlotSlice) (budget : Std.Usize)
    (events : ByteWrite.Events) (c : SaveCut) := do
  let output ← replica.encode_receipts_bounded slots budget
  match output with
  | none => ok (false,some (encode old))
  | some v => saveReceipt (encode old) [v.slice] events c

theorem guardedEmpty (old next : SlotsOut) (c : SaveCut) :
    guardedSave old next [] c = ok (false,some (encode old)) := by
  unfold guardedSave
  split
  · rename_i fit
    have size : next.length ≤ Usize.max := by
      have := enough next
      simp [encode] at fit
      omega
    let slots := Slice.from next size
    have same : slots.val = next := by simp [slots]
    obtain ⟨out,h,bytes⟩ := encodeExact slots (by rw [same]; exact fit)
    have nonempty : out.slice.length ≠ 0 := by
      change out.val.length ≠ 0
      simp [bytes,encode]
    have fail : writing.complete_loop ByteWrite.device ([],[]) out.slice = ok (false,[],[]) := by
      unfold writing.complete_loop
      rw [loop]
      simp [writing.complete_loop.body,core.slice.Slice.is_empty,nonempty,ByteWrite.device]
    change singleSave old slots [] c = _
    simp [singleSave,h,saveReceipt,ByteWrite.drain,writing.complete,fail,confirmed,receiptCut]
  · rfl

theorem boundedRefines (old : SlotsOut) (slots : SlotSlice) (b : Std.Usize)
    (es : ByteWrite.Events) (c : SaveCut) :
    boundedSave old slots b es c = guardedSave old slots.val
      (if (encode slots.val).length ≤ b.val then es else []) c := by
  unfold boundedSave
  rw [boundedExact]
  by_cases fit : (encode slots.val).length ≤ b.val
  · have room : (encode slots.val).length ≤ Usize.max := fit.trans (by scalar_tac)
    obtain ⟨v,h,_⟩ := encodeExact slots room
    have eq : ∀ h, Slice.from slots.val h = slots := by
      intro h
      apply Slice.ext
      simp
    simp [fit,guardedSave,room,eq,singleSave,h]
  · simp [fit,guardedEmpty]

theorem maxBudget (old : SlotsOut) (slots : SlotSlice) (b : Std.Usize)
    (full : b.val = Usize.max) (es : ByteWrite.Events) (c : SaveCut) :
    boundedSave old slots b es c = guardedSave old slots.val es c := by
  rw [boundedRefines,full]
  split
  · rfl
  · rename_i over
    simp [guardedSave,over]

end ReceiptWire
end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
