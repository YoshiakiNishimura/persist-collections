import ReplicaWireCursor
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

-- The flag separates a failed output allocation from malformed input.
def decodeCursor (allow : CanPush) (fuel : Std.Usize) (input : Bytes) :
    Result (Bool × Option SlotsOut) := do
  if input.take 2 = [82#u8,1#u8] then
    let r ← replica.receipt_body (cursor allow) ⟨input.drop 2,[],false⟩ fuel
    ok (r.2.failed,visible r)
  else ok (false,none)

theorem cursorLaw (allow : CanPush) (fuel : Std.Usize) (input : Bytes)
    (fit : input.length ≤ Usize.max) :
    decodeCursor allow fuel input = ok (false,decode fuel.val input) ∨
    (decodeCursor allow fuel input = ok (true,none) ∧ ∃ prior x, allow prior x = false) := by
  by_cases header : input.take 2 = [82#u8,1#u8]
  · obtain ⟨r,eq,fail,pass⟩ := extractedBody allow fuel (input.drop 2) (by simp; omega)
    cases h : r.2.failed with
    | false => left; simp [decodeCursor,decode,header,eq,h,pass h]
    | true =>
      obtain ⟨bad,x,denied⟩ := fail h
      exact .inr ⟨by simp [decodeCursor,header,eq,h,visible,bad],_,x,denied⟩
  · left; simp [decodeCursor,decode,header]

theorem cursorCanonical (fuel : Std.Usize) (input : Bytes) (fit : input.length ≤ Usize.max)
    (xs : SlotsOut) :
    decodeCursor (fun _ _ => true) fuel input = ok (false,some xs) ↔
      encode xs = input ∧ xs.length ≤ fuel.val := by
  rcases cursorLaw (fun _ _ => true) fuel input fit with normal|⟨_,_,_,bad⟩
  · simp [normal,canonical]
  · contradiction

def dispatch {α : Type} (allow : CanPush) (fuel : Std.Usize) (input : Bytes)
    (access : SlotsOut → α) := do
  let (_,slots) ← decodeCursor allow fuel input
  ok (slots.map access)

theorem noDispatch {α : Type} (allow : CanPush) (fuel : Std.Usize) (input : Bytes)
    (fit : input.length ≤ Usize.max) (access : SlotsOut → α)
    (bad : decode fuel.val input = none) : dispatch allow fuel input access = ok none := by
  rcases cursorLaw allow fuel input fit with normal|⟨failure,_⟩ <;>
    simp_all [dispatch]

theorem cursorCTL {s t : Damaged diff} {log disk} (run : FileRun s t log disk)
    (start : Word) (exactStart : start.val = s.recovered.round.head.val)
    (fuel : Std.Usize) (allow : CanPush) (fit : disk.length ≤ Usize.max) :
    ∃ slots final, encode slots = disk ∧
      (dispatch allow fuel disk (checkedReplay (start,start)) =
        ok (if slots.length ≤ fuel.val then some (ok (some final)) else none) ∨
       (decodeCursor allow fuel disk = ok (true,none) ∧
        dispatch allow fuel disk (checkedReplay (start,start)) = ok none)) ∧
      final.1.val ≤ t.recovered.round.head.val ∧ t.recovered.round.head.val ≤ final.2.val ∧
      AG (machine diff) (point t.recovered) (guarantee (machine diff) (version s.recovered)) := by
  obtain ⟨slots,final,read,replay,lo,hi,ctl⟩ := boundedReplay run start exactStart fuel.val
  refine ⟨slots,final,((canonical _ _ _).mp read).1,?_,lo,hi,ctl⟩
  rcases cursorLaw allow fuel disk fit with normal|⟨failed,_⟩
  · left
    rw [← replay]
    simp [dispatch,normal,withDecoded]
  · exact .inr ⟨failed,by simp [dispatch,failed]⟩

theorem allocationStops {α : Type} (allow : CanPush) (fuel : Std.Usize) (input : Bytes)
    (access : SlotsOut → α) (failed : decodeCursor allow fuel input = ok (true,none)) :
    dispatch allow fuel input access = ok none := by
  simp [dispatch,failed]

theorem truncatedStops {α : Type} (allow : CanPush) (fuel : Std.Usize) (xs : SlotsOut)
    (n : Nat) (fit : n ≤ Usize.max) (short : n < (encode xs).length) (access : SlotsOut → α) :
    dispatch allow fuel ((encode xs).take n) access = ok none :=
  noDispatch _ _ _ (by simp; omega) _ (truncated _ _ _ short)

theorem budgetStops {α : Type} (allow : CanPush) (fuel : Std.Usize) (xs : SlotsOut)
    (fit : (encode xs).length ≤ Usize.max) (over : fuel.val < xs.length) (access : SlotsOut → α) :
    dispatch allow fuel (encode xs) access = ok none := by
  apply noDispatch _ _ _ fit
  have read : codec.decode (encode xs) = some xs := by simpa [codec,serialized] using codec.roundtrip xs
  have h := boundedRead fuel.val _ _ read id
  simpa [withDecoded,Nat.not_le_of_lt over] using h

end ReceiptWire
end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
