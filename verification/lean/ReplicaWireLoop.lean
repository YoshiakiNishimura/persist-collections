import ReplicaWireScalar
import ReplicaWireRun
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
-- Extracted scalar operations, lifted over the eight wire bytes.
def splitLoop : Nat → Word → Result Bytes
  | 0,_ => ok []
  | k+1,n => do
    let (b,h) ← replica.receipt_split n
    let tail ← splitLoop k h
    ok (b :: tail)

theorem splitLoopEq (k : Nat) (n : Word) :
    splitLoop k n = ok (digitsLE k n.val) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    obtain ⟨b,h,eq,lo,hi⟩ := splitExact n
    have low : b = UScalar.ofNatCore (n.val%256) (Nat.mod_lt _ (by decide : 0 < 256)) :=
      UScalar.eq_of_val_eq lo
    simp [splitLoop,eq,ih,digitsLE,low,hi]

def assemble : Bytes → Result (Option Word)
  | [] => ok (some 0#u64)
  | b::bs => do
    let high ← assemble bs
    match high with
    | none => ok none
    | some h => replica.receipt_prepend b h

theorem assembleEq (bs : Bytes) (len : bs.length ≤ 8) :
    ∃ n, assemble bs = ok (some n) ∧ n.val = number bs := by
  induction bs with
  | nil => exact ⟨0#u64,rfl,rfl⟩
  | cons b bs ih =>
    simp only [List.length_cons] at len
    obtain ⟨h,eq,value⟩ := ih (by omega)
    have fit : h.val < 2^56 := by
      rw [value]
      exact lt_of_lt_of_le (digitInverse bs).1
        (Nat.pow_le_pow_right (by decide : 0 < 256) (show bs.length ≤ 7 by omega))
    obtain ⟨n,step,val⟩ := prependExact b h fit
    exact ⟨n,by simp [assemble,eq,step],by rw [val,value,number]⟩

def sizeOfTail (bs : Bytes) : Std.Usize :=
  UScalar.ofNatCore (min Usize.max bs.length) (by have h := min_le_left Usize.max bs.length; scalar_tac)

def parsed : Nat → Bytes → Result (Option (List (Option Word)))
  | _,[] => ok none
  | fuel,b::bs => do
    let t ← replica.receipt_tag b (sizeOfTail bs) (decide (fuel = 0))
    match t with
    | none => ok none
    | some tag =>
      if tag = 255#u8 then ok (some [])
      else match fuel with
      | 0 => ok none
      | k+1 =>
        if tag = 0#u8 then do
          let rest ← parsed k bs
          ok (rest.map (none :: ·))
        else do
          let n ← assemble (bs.take 8)
          match n with
          | none => ok none
          | some v =>
            let rest ← parsed k (bs.drop 8)
            ok (rest.map (some v :: ·))

theorem parsedEq (fuel : Nat) (bs : Bytes) (fit : bs.length ≤ Usize.max) :
    parsed fuel bs = ok (parse fuel bs) := by
  induction fuel generalizing bs with
  | zero =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      have len : (sizeOfTail bs).val = bs.length := by
        simp [sizeOfTail,min_eq_right (show bs.length ≤ Usize.max by simp at fit; omega)]
      by_cases tag : b = 255#u8
      · cases bs <;> simp [parsed,tagSpec,len,tag,parse]
      · simp [parsed,tagSpec,tag,parse]
  | succ k ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      have small : bs.length ≤ Usize.max := by simp at fit; omega
      have len : (sizeOfTail bs).val = bs.length := by simp [sizeOfTail,min_eq_right small]
      by_cases endTag : b = 255#u8
      · cases bs <;> simp [parsed,tagSpec,len,endTag,parse]
      by_cases empty : b = 0#u8
      · simp [parsed,tagSpec,len,empty,parse,ih bs small]
      by_cases valid : b = 1#u8 ∧ 8 ≤ bs.length
      · obtain ⟨n,eq,val⟩ := assembleEq (bs.take 8) (by simp)
        have capEq : ReplicaCost.cap (number (bs.take 8)) = n := by
          apply UScalar.eq_of_val_eq
          rw [← val]
          simp [ReplicaCost.cap,min_eq_right (show n.val ≤ 18446744073709551615 by scalar_tac)]
        have next := ih (bs.drop 8) (by simp; omega)
        simp [parsed,tagSpec,len,valid.1,valid.2,parse,eq,next,capEq]
      · simp [parsed,tagSpec,len,endTag,empty,valid,parse]

def emitted : List (Option Word) → Result Bytes
  | [] => ok [255#u8]
  | none::xs => do
    let rest ← emitted xs
    ok (0#u8 :: rest)
  | some n::xs => do
    let digits ← splitLoop 8 n
    let rest ← emitted xs
    ok (1#u8 :: (digits ++ rest))

theorem emittedEq (xs : List (Option Word)) : emitted xs = ok (body xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [emitted,body,splitLoopEq,ih]

def readWire (fuel : Nat) (input : Bytes) :=
  if input.take 2 = [82#u8,1#u8] then parsed fuel (input.drop 2) else ok none

theorem readWireEq (fuel : Nat) (input : Bytes) (fit : input.length ≤ Usize.max) :
    readWire fuel input = ok (decode fuel input) := by
  unfold readWire decode
  split
  · exact parsedEq _ _ (by simp; omega)
  · rfl

theorem acceptedWire (fuel : Nat) (input : Bytes) (fit : input.length ≤ Usize.max)
    (xs : List (Option Word)) :
    readWire fuel input = ok (some xs) ↔ encode xs = input ∧ xs.length ≤ fuel := by
  rw [readWireEq _ _ fit,Result.ok.injEq,canonical]

theorem rejectWirePrefix (xs : List (Option Word)) (n fuel : Nat)
    (short : n < (encode xs).length) (fit : n ≤ Usize.max) :
    readWire fuel ((encode xs).take n) = ok none := by
  rw [readWireEq _ _ (by simp; omega),truncated _ _ _ short]

def replayWire (start : Word) (fuel : Nat) (disk : Bytes) := do
  let slots ← readWire fuel disk
  ok (slots.map (checkedReplay (start,start)))

theorem wireReplayCTL {s t : Damaged diff} {log disk} (run : FileRun s t log disk)
    (start : Word) (exactStart : start.val = s.recovered.round.head.val) (fuel : Nat)
    (fit : disk.length ≤ Usize.max) :
    ∃ slots final, encode slots = disk ∧
      replayWire start fuel disk =
        ok (if slots.length ≤ fuel then some (ok (some final)) else none) ∧
      final.1.val ≤ t.recovered.round.head.val ∧ t.recovered.round.head.val ≤ final.2.val ∧
      AG (machine diff) (point t.recovered) (guarantee (machine diff) (version s.recovered)) := by
  obtain ⟨slots,final,read,replayed,lo,hi,ctl⟩ := boundedReplay run start exactStart fuel
  refine ⟨slots,final,((canonical _ _ _).mp read).1,?_,lo,hi,ctl⟩
  rw [← replayed]
  simp [replayWire,readWireEq _ _ fit,withDecoded]

end ReceiptWire
end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
