import ReplicaWireInput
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
-- Concrete adapter calls on the shrinking suffix.
def sliceCursor (allow : CanPush) : replica.ReceiptCursor State where
  next_tag s :=
    if h : s.bytes.length ≤ Usize.max then tagAdapter (Slice.from s.bytes h) s.rev s.failed
    else ok (none,s)
  word s :=
    if h : s.bytes.length ≤ Usize.max then wordAdapter (Slice.from s.bytes h) s.rev s.failed
    else ok (none,s)
  push_slot := (cursor allow).push_slot

theorem bodyEq (allow : CanPush) (f : Std.Usize) (bs : Bytes) (acc : SlotsOut)
    (fit : bs.length ≤ Usize.max) :
    replica.receipt_body_loop.body (sliceCursor allow) ⟨bs,acc,false⟩ f =
      replica.receipt_body_loop.body (cursor allow) ⟨bs,acc,false⟩ f := by
  have tag : (sliceCursor allow).next_tag ⟨bs,acc,false⟩ =
      (cursor allow).next_tag ⟨bs,acc,false⟩ := by
    simp only [sliceCursor,dite_eq_left fit]
    simpa using tagAdapterEq (Slice.from bs fit) acc false allow
  have word (tail : Bytes) (small : tail.length ≤ Usize.max) :
      (sliceCursor allow).word ⟨tail,acc,false⟩ = (cursor allow).word ⟨tail,acc,false⟩ := by
    simp only [sliceCursor,dite_eq_left small]
    simpa using wordAdapterEq (Slice.from tail small) acc false allow
  unfold replica.receipt_body_loop.body
  rw [tag]
  cases bs with
  | nil => simp [cursor]
  | cons b tail =>
    have next : (cursor allow).next_tag ⟨b::tail,acc,false⟩ =
        ok (some (b,sizeOfTail tail),⟨tail,acc,false⟩) := rfl
    simp [next,word tail (by simp at fit; omega)]
    rfl

theorem progress (allow : CanPush) (f : Std.Usize) (bs : Bytes) (acc : SlotsOut)
    (fit : bs.length ≤ Usize.max) :
    ∃ c, replica.receipt_body_loop.body (cursor allow) ⟨bs,acc,false⟩ f = ok c ∧
      match c with
      | .done _ => True
      | .cont (next,k) => next.bytes.length < bs.length ∧ next.bytes.length ≤ Usize.max ∧ next.failed = false ∧ k.val < f.val := by
  cases bs with
  | nil => exact ⟨.done (false,⟨[],acc,false⟩),by simp [replica.receipt_body_loop.body,cursor],trivial⟩
  | cons b bs =>
    have small : bs.length ≤ Usize.max := by simp at fit; omega
    have len : (sizeOfTail bs).val = bs.length := by simp [sizeOfTail,min_eq_right small]
    by_cases term : b = 255#u8 ∧ bs = []
    · rcases term with ⟨rfl,rfl⟩
      exact ⟨_,endStep _ _ _,trivial⟩
    by_cases yes : f ≠ 0#usize ∧ (b = 0#u8 ∨ b = 1#u8 ∧ 8 ≤ bs.length)
    · obtain ⟨pos,kind⟩ := yes
      obtain ⟨k,dec,dk⟩ := decExists f (by scalar_tac)
      rcases kind with rfl|⟨rfl,enough⟩
      · refine ⟨_,pushStep allow f k acc bs pos dec,?_⟩
        cases h : allow acc none <;> simp; omega
      · obtain ⟨n,eq,_⟩ := assembleEq (bs.take 8) (by simp)
        refine ⟨_,wordStep allow f k acc bs pos dec small enough n eq,?_⟩
        cases h : allow acc (some n) <;> simp; omega
    · have bad : replica.receipt_tag b (sizeOfTail bs) (decide (f = 0#usize)) = ok none := by
        simp [tagSpec,len,term]
        grind
      exact ⟨.done (false,⟨bs,acc,false⟩),by simp [replica.receipt_body_loop.body,cursor,bad],trivial⟩

theorem sliceLoopEq (allow : CanPush) (f : Std.Usize) (bs : Bytes) (acc : SlotsOut)
    (fit : bs.length ≤ Usize.max) :
    replica.receipt_body_loop (sliceCursor allow) ⟨bs,acc,false⟩ f =
      replica.receipt_body_loop (cursor allow) ⟨bs,acc,false⟩ f := by
  obtain ⟨c,eq,inv⟩ := progress allow f bs acc fit
  unfold replica.receipt_body_loop
  conv => lhs; rw [loop]
  conv => rhs; rw [loop]
  cases c with
  | done => simp [bodyEq allow f bs acc fit,eq]
  | cont p =>
    rcases p with ⟨⟨tail,out,failed⟩,k⟩
    obtain ⟨_,len,rfl,lt⟩ := inv
    simp [bodyEq allow f bs acc fit,eq]
    exact sliceLoopEq allow k tail out len
termination_by f.val
def sliceDecode (allow : CanPush) (fuel : Std.Usize) (input : Input) :
    Result (Bool × Option SlotsOut) := do
  let checked ← replica.receipt_header input
  match checked with
  | none => ok (false,none)
  | some tail =>
    let r ← replica.receipt_body (sliceCursor allow) ⟨tail.val,[],false⟩ fuel
    ok (r.2.failed,visible r)

theorem sliceDecodeEq (allow : CanPush) (fuel : Std.Usize) (input : Input) :
    sliceDecode allow fuel input = decodeCursor allow fuel input.val := by
  have fit : (input.val.drop 2).length ≤ Usize.max := by
    have h := input.property
    simp
    omega
  by_cases head : input.val.take 2 = [82#u8,1#u8]
  · simp [sliceDecode,headerSpec,head,Slice.getElem!_val_drop,
      replica.receipt_body,sliceLoopEq allow fuel _ [] fit,decodeCursor]
  · simp [sliceDecode,headerSpec,head,decodeCursor]

theorem sliceCanonical (fuel : Std.Usize) (input : Input) (xs : SlotsOut) :
    sliceDecode (fun _ _ => true) fuel input = ok (false,some xs) ↔
      encode xs = input.val ∧ xs.length ≤ fuel.val := by
  rw [sliceDecodeEq,cursorCanonical _ _ input.property]

def sliceDispatch {α : Type} (allow : CanPush) (fuel : Std.Usize) (input : Input)
    (access : SlotsOut → α) := do
  let (_,slots) ← sliceDecode allow fuel input
  ok (slots.map access)

theorem sliceDispatchEq {α : Type} (allow : CanPush) (fuel : Std.Usize) (input : Input)
    (access : SlotsOut → α) :
    sliceDispatch allow fuel input access = dispatch allow fuel input.val access := by
  rw [sliceDispatch,sliceDecodeEq,dispatch]

theorem sliceReject {α : Type} (allow : CanPush) (fuel : Std.Usize) (input : Input)
    (access : SlotsOut → α)
    (reject : decode fuel.val input.val = none ∨ sliceDecode allow fuel input = ok (true,none)) :
    sliceDispatch allow fuel input access = ok none := by
  rw [sliceDispatchEq]
  rcases reject with malformed|allocation
  · exact noDispatch _ _ _ input.property _ malformed
  · rw [sliceDecodeEq] at allocation
    exact allocationStops _ _ _ _ allocation

theorem sliceCTL {s t : Damaged diff} {log} {disk : Input} (run : FileRun s t log disk.val)
    (start : Word) (exactStart : start.val = s.recovered.round.head.val)
    (fuel : Std.Usize) (allow : CanPush) :
    ∃ slots final, encode slots = disk.val ∧
      (sliceDispatch allow fuel disk (checkedReplay (start,start)) =
        ok (if slots.length ≤ fuel.val then some (ok (some final)) else none) ∨
       (sliceDecode allow fuel disk = ok (true,none) ∧
        sliceDispatch allow fuel disk (checkedReplay (start,start)) = ok none)) ∧
      final.1.val ≤ t.recovered.round.head.val ∧ t.recovered.round.head.val ≤ final.2.val ∧
      AG (machine diff) (point t.recovered) (guarantee (machine diff) (version s.recovered)) := by
  simp only [sliceDispatchEq,sliceDecodeEq]
  exact cursorCTL run start exactStart fuel allow disk.property

end ReceiptWire
end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
