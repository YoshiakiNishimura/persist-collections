import ReplicaCursorRecovery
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
-- Verified input slices.
abbrev Input := Slice Std.U8

theorem headerSpec (s : Input) :
    replica.receipt_header s = ok
      (if s.val.take 2 = [82#u8,1#u8] then some (s.drop 2#usize) else none) := by
  cases eq : s.val with
  | nil => simp [replica.receipt_header,eq]
  | cons b bs =>
    cases bs with
    | nil => simp [replica.receipt_header,eq]
    | cons c cs =>
      simp [replica.receipt_header,eq,Slice.index_usize,
        core.slice.index.SliceIndexRangeFromUsizeSlice.index]
      split_ifs <;> simp_all

theorem nextSpec (s : Input) (b : Std.U8) (bs : Bytes) (eq : s.val = b::bs) :
    replica.receipt_next s = ok (some (b,(s.drop 1#usize).len,s.drop 1#usize)) := by
  simp [replica.receipt_next,core.slice.Slice.is_empty,eq,Slice.index_usize,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index]

theorem nextEmpty (s : Input) (empty : s.val = []) : replica.receipt_next s = ok none := by
  simp [replica.receipt_next,core.slice.Slice.is_empty,empty]

theorem wordLoop (s : Input) (fit : 8 ≤ s.val.length) (k : Nat) (i : Std.Usize) (eq : i.val = k)
    (small : k ≤ 8) (acc : Word) (inv : acc.val = number ((s.val.take 8).drop k)) :
    ∃ n, replica.receipt_word_loop s i acc = ok (some (n,s.drop 8#usize)) ∧
      n.val = number (s.val.take 8) := by
  induction k generalizing i acc with
  | zero =>
    refine ⟨acc,?_,by simpa using inv⟩
    unfold replica.receipt_word_loop
    rw [loop]
    have z : i = 0#usize := by scalar_tac
    simp [replica.receipt_word_loop.body,z,fit,
      core.slice.index.SliceIndexRangeFromUsizeSlice.index]
  | succ k ih =>
    have idx : k < (s.val.take 8).length := by simp; omega
    have atS : k < s.val.length := by omega
    have pos : i > 0#usize := by scalar_tac
    obtain ⟨j,dec,stepEq⟩ := decExists i (by omega)
    have jEq : j.val = k := by omega
    have read : Slice.index_usize s j = ok s.val[k] := by
      simp [Slice.index_usize,jEq,atS]
    have boundAcc : acc.val < 2^56 := by
      rw [inv]
      apply lt_of_lt_of_le (digitInverse _).1
      exact Nat.pow_le_pow_right (by decide : 0 < 256)
        (show ((s.val.take 8).drop (k+1)).length ≤ 7 by simp; omega)
    obtain ⟨next,prepend,value⟩ := prependExact s.val[k] acc boundAcc
    have nextEq : next.val = number ((s.val.take 8).drop k) := by
      rw [List.drop_eq_getElem_cons idx,List.getElem_take,number,value,inv]
    obtain ⟨n,recEq,val⟩ := ih j jEq (by omega) next nextEq
    refine ⟨n,?_,val⟩
    have step : replica.receipt_word_loop.body s i acc = ok (.cont (j,next)) := by
      simp [replica.receipt_word_loop.body,pos,dec,read,prepend]
    unfold replica.receipt_word_loop
    rw [loop]
    simp [step]
    exact recEq

theorem wordSpec (s : Input) :
    replica.receipt_word s = ok (if 8 ≤ s.val.length then
      some (ReplicaCost.cap (number (s.val.take 8)),s.drop 8#usize) else none) := by
  by_cases fit : 8 ≤ s.val.length
  · have init : (0#u64).val = number ((s.val.take 8).drop 8) := by simp [number]
    obtain ⟨n,eq,val⟩ := wordLoop s fit 8 8#usize rfl le_rfl 0#u64 init
    have capEq : ReplicaCost.cap (number (s.val.take 8)) = n := by
      apply UScalar.eq_of_val_eq
      rw [← val]
      simp [ReplicaCost.cap,min_eq_right (show n.val ≤ 18446744073709551615 by scalar_tac)]
    simp [replica.receipt_word,fit,Nat.not_lt.mpr fit,eq,capEq]
  · simp [replica.receipt_word,fit,Nat.lt_of_not_ge fit]
-- Simulation of a single adapter call on every Rust-representable suffix.
def tagAdapter (s : Input) (acc : SlotsOut) (err : Bool) :
    Result (Option (Std.U8 × Std.Usize) × State) := do
  let x ← replica.receipt_next s
  match x with
  | none => ok (none,⟨s.val,acc,err⟩)
  | some (b,n,tail) => ok (some (b,n),⟨tail.val,acc,err⟩)

def wordAdapter (s : Input) (acc : SlotsOut) (err : Bool) :
    Result (Option Word × State) := do
  let x ← replica.receipt_word s
  match x with
  | none => ok (none,⟨s.val,acc,err⟩)
  | some (n,tail) => ok (some n,⟨tail.val,acc,err⟩)

theorem tagAdapterEq (s : Input) (acc : SlotsOut) (err : Bool) (allow : CanPush) :
    tagAdapter s acc err = (cursor allow).next_tag ⟨s.val,acc,err⟩ := by
  cases eq : s.val with
  | nil => simp [tagAdapter,nextEmpty s eq,cursor,eq]
  | cons b bs =>
    have same : (s.drop 1#usize).len = sizeOfTail bs := by
      apply UScalar.eq_of_val_eq
      have fit : bs.length ≤ Usize.max := by
        have h := s.property
        rw [eq] at h
        simp at h
        omega
      simp [sizeOfTail,Slice.getElem!_val_drop,eq,min_eq_right fit]
    simp [tagAdapter,nextSpec s b bs eq,same,Slice.getElem!_val_drop,cursor,eq]

theorem wordAdapterEq (s : Input) (acc : SlotsOut) (err : Bool) (allow : CanPush) :
    wordAdapter s acc err = (cursor allow).word ⟨s.val,acc,err⟩ := by
  by_cases fit : 8 ≤ s.val.length
  · obtain ⟨n,eq,val⟩ := assembleEq (s.val.take 8) (by simp)
    have capEq : ReplicaCost.cap (number (s.val.take 8)) = n := by
      apply UScalar.eq_of_val_eq
      rw [← val]
      simp [ReplicaCost.cap,min_eq_right (show n.val ≤ 18446744073709551615 by scalar_tac)]
    simp [wordAdapter,wordSpec,fit,capEq,Slice.getElem!_val_drop,cursor,Nat.not_lt.mpr fit,eq]
  · simp [wordAdapter,wordSpec,fit,cursor,Nat.lt_of_not_ge fit]

end ReceiptWire
end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
