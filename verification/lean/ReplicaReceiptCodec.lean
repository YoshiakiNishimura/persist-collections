import ReplicaReservationFile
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
abbrev Bytes := ByteWrite.Bytes

def digitsLE : Nat → Nat → Bytes
  | 0,_ => []
  | k+1,n => UScalar.ofNatCore (n%256) (Nat.mod_lt _ (by decide : 0 < 256)) :: digitsLE k (n/256)

def number : Bytes → Nat
  | [] => 0
  | b :: bs => b.val + 256 * number bs

theorem digitLength (k n) : (digitsLE k n).length = k := by
  induction k generalizing n <;> simp [digitsLE, *]

theorem numberDigits (k n : Nat) (fit : n < 256^k) : number (digitsLE k n) = n := by
  induction k generalizing n with
  | zero => simp at fit; simp [digitsLE,number]; omega
  | succ k ih =>
    rw [Nat.pow_succ] at fit
    simp only [digitsLE,number,UScalar.ofNatCore_val_eq,ih (n/256) (by omega)]
    omega

def body : List (Option Word) → Bytes
  | [] => [255#u8]
  | none::xs => 0#u8 :: body xs
  | some n::xs => 1#u8 :: (digitsLE 8 n.val ++ body xs)

def parse : Nat → Bytes → Option (List (Option Word))
  | _,[] => none
  | fuel,b::bs =>
    if b = 255#u8 then if bs = [] then some [] else none
    else match fuel with
    | 0 => none
    | k+1 =>
      if b = 0#u8 then (parse k bs).map (none :: ·)
      else if b = 1#u8 ∧ 8 ≤ bs.length then
        (parse k (bs.drop 8)).map (some (ReplicaCost.cap (number (bs.take 8))) :: ·)
      else none

theorem roundBody (xs : List (Option Word)) (fuel : Nat) (fit : xs.length ≤ fuel) :
    parse fuel (body xs) = some xs := by
  induction xs generalizing fuel with
  | nil => cases fuel <;> simp [body,parse]
  | cons x xs ih =>
    cases fuel with
    | zero => simp at fit
    | succ k =>
      have ok := ih k (by simpa using fit)
      cases x with
      | none => simp [body,parse,ok]
      | some n =>
        have h := digitLength 8 n.val
        have dec : ReplicaCost.cap (number (digitsLE 8 n.val)) = n := by
          apply UScalar.eq_of_val_eq
          rw [numberDigits _ _ (Nat.lt_succ_of_le (bound n))]
          simp [ReplicaCost.cap,min_eq_right (bound n)]
        have take : ∀ ys, (digitsLE 8 n.val ++ ys).take 8 = digitsLE 8 n.val := by intro ys; simpa only [h] using @List.take_left _ (digitsLE 8 n.val) ys
        have drop : ∀ ys, (digitsLE 8 n.val ++ ys).drop 8 = ys := by intro ys; simpa only [h] using @List.drop_left _ (digitsLE 8 n.val) ys
        simp [body,parse,h,take,drop,ok,dec]


def encode (xs : List (Option Word)) : Bytes := 82#u8 :: 1#u8 :: body xs

def decode (fuel : Nat) (input : Bytes) :=
  if input.take 2 = [82#u8,1#u8] then parse fuel (input.drop 2) else none

def singleton (b : Std.U8) : Buffer := Slice.from [b] (by simp; scalar_tac)

theorem serialized (bs : Bytes) : ByteWrite.payload (bs.map singleton) = bs := by
  induction bs <;> simp_all [ByteWrite.payload,singleton]

theorem enough (xs : List (Option Word)) : xs.length ≤ (body xs).length := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases x <;> simp [body,digitLength] <;> omega

def codec : ReceiptCodec where
  encode xs := (encode xs).map singleton
  decode bs := decode bs.length bs
  roundtrip xs := by
    rw [serialized]
    simp [decode,encode]
    apply roundBody
    have := enough xs
    omega

theorem wireExample :
    encode [none,some 578437695752307201#u64,some 18446744073709551615#u64] =
      [82#u8,1#u8,0#u8,1#u8,1#u8,2#u8,3#u8,4#u8,5#u8,6#u8,7#u8,8#u8,1#u8,
       255#u8,255#u8,255#u8,255#u8,255#u8,255#u8,255#u8,255#u8,255#u8] := by decide +kernel

end ReceiptWire
end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
