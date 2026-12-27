import ReplicaSliceRecovery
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

abbrev Output := alloc.vec.Vec (Option Word)

abbrev appendSlot := replica.receipt_append

theorem reserveFailure (v : Output) (slot : Option Word) :
    appendSlot v slot false = ok (false,v) := rfl

theorem appendSuccess (v : Output) (slot : Option Word) (room : v.val.length < Usize.max) :
    ∃ out, appendSlot v slot true = ok (true,out) ∧
      out.val.reverse = slot :: v.val.reverse ∧ out.val.length = v.val.length + 1 := by
  have spec := alloc.vec.Vec.push_spec v slot room
  have push : ∃ out, v.push slot = ok out ∧ out.val = v.val ++ [slot] := by
    cases eq : v.push slot <;> simp_all
  obtain ⟨out,eq,bytes⟩ := push
  exact ⟨out,by simp [appendSlot,replica.receipt_append,eq],by simp [bytes],by simp [bytes]⟩

def boundedPush (allow : CanPush) : CanPush :=
  fun acc slot => decide (acc.length < Usize.max) && allow acc slot

-- State.rev represents the vector in reverse order. Conversion here is a
-- proof representation, not a runtime copy of the growing output.
def vectorPush (allow : CanPush) (s : State) (slot : Option Word) : Result (Bool × State) := do
  if h : s.rev.length < Usize.max then
    let v : Output := alloc.vec.Vec.from s.rev.reverse (by simp; omega)
    let (success,out) ← appendSlot v slot (allow s.rev slot)
    ok (success,⟨s.bytes,out.val.reverse,s.failed || !success⟩)
  else ok (false,{s with failed := true})

theorem vectorPushEq (allow : CanPush) (s : State) (slot : Option Word) :
    vectorPush allow s slot = (cursor (boundedPush allow)).push_slot s slot := by
  rcases s with ⟨bytes,acc,failed⟩
  by_cases room : acc.length < Usize.max
  · let v : Output := alloc.vec.Vec.from acc.reverse (by simp; omega)
    cases h : allow acc slot with
    | false => simp [vectorPush,room,h,reserveFailure,cursor,boundedPush]
    | true =>
      obtain ⟨out,eq,rev,_⟩ := appendSuccess v slot (by simpa [v] using room)
      simp [v] at eq rev
      simp [vectorPush,room,h,eq,rev,cursor,boundedPush]
  · simp [vectorPush,room,cursor,boundedPush]


def vectorCursor (allow : CanPush) : replica.ReceiptCursor State :=
  { sliceCursor allow with push_slot := vectorPush allow }

theorem vectorCursorEq (allow : CanPush) :
    vectorCursor allow = sliceCursor (boundedPush allow) := by
  have eq : vectorPush allow = (cursor (boundedPush allow)).push_slot :=
    funext fun s => funext fun slot => vectorPushEq allow s slot
  rw [vectorCursor,eq]
  rfl

theorem budgetInvariant (allow : CanPush) (fuel : Nat) (bs : Bytes) (acc : SlotsOut)
    (fit : acc.length + fuel ≤ Usize.max) :
    outcome (boundedPush allow) fuel bs acc = outcome allow fuel bs acc := by
  induction fuel generalizing bs acc with
  | zero => cases bs <;> simp [outcome]
  | succ k ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      have guard (slot) : boundedPush allow acc slot = allow acc slot := by
        simp [boundedPush,show acc.length < Usize.max by omega]
      have next (tail : Bytes) (slot : Option Word) :=
        ih tail (slot::acc) (by simp; omega)
      simp only [outcome,guard,next]

theorem vectorLoop (allow : CanPush) (fuel : Std.Usize) (input : Input) :
    replica.receipt_body (vectorCursor allow) ⟨input.val,[],false⟩ fuel =
    replica.receipt_body (sliceCursor allow) ⟨input.val,[],false⟩ fuel := by
  rw [vectorCursorEq]
  simp only [replica.receipt_body,sliceLoopEq _ _ _ _ input.property]
  change execute _ _ _ _ = execute _ _ _ _
  rw [executeEq _ fuel.val _ rfl _ input.property,executeEq allow fuel.val _ rfl _ input.property]
  rw [budgetInvariant _ _ _ _ (by simp; scalar_tac)]

abbrev Reservation (E : Type) := core.result.Result Unit E

def granted {E : Type} : Reservation E → Bool
  | .Ok _ => true
  | .Err _ => false

theorem reservedFailure {E : Type} (v : Output) (slot : Option Word) (e : E) :
    replica.receipt_reserved v slot (.Err e) = ok ((false,some e),v) := by
  simp [replica.receipt_reserved,replica.receipt_append]

theorem reservedSuccess {E : Type} (v : Output) (slot : Option Word)
    (room : v.val.length < Usize.max) :
    ∃ out, replica.receipt_reserved v slot (.Ok () : Reservation E) = ok ((true,none),out) ∧
      out.val.reverse = slot :: v.val.reverse ∧ out.val.length = v.val.length + 1 := by
  obtain ⟨out,h,rev,size⟩ := appendSuccess v slot room
  unfold appendSlot at h
  exact ⟨out,by simp [replica.receipt_reserved,h],rev,size⟩

def reservedStep {E : Type} (v : Output) (slot : Option Word) (r : Reservation E) :
    Result (Bool × Output) := do
  let ((success,_),out) ← replica.receipt_reserved v slot r
  ok (success,out)

theorem reservedStepEq {E : Type} (v : Output) (slot : Option Word) (r : Reservation E)
    (room : v.val.length < Usize.max) :
    reservedStep v slot r = appendSlot v slot (granted r) := by
  cases r with
  | Err e => simp [reservedStep,reservedFailure,granted,reserveFailure]
  | Ok u =>
    obtain ⟨out,h,_⟩ := appendSuccess v slot room
    unfold appendSlot at h
    simp [reservedStep,replica.receipt_reserved,granted,appendSlot,h]

abbrev Reservations (E : Type) := SlotsOut → Option Word → Reservation E

def permissions {E : Type} (reserve : Reservations E) : CanPush :=
  fun acc slot => granted (reserve acc slot)

def reservedPush {E : Type} (reserve : Reservations E) (s : State) (slot : Option Word) :
    Result (Bool × State) := do
  if h : s.rev.length < Usize.max then
    let v : Output := alloc.vec.Vec.from s.rev.reverse (by simp; omega)
    let (success,out) ← reservedStep v slot (reserve s.rev slot)
    ok (success,⟨s.bytes,out.val.reverse,s.failed || !success⟩)
  else ok (false,{s with failed := true})

def reservedCursor {E : Type} (reserve : Reservations E) : replica.ReceiptCursor State :=
  { sliceCursor (permissions reserve) with push_slot := reservedPush reserve }

theorem reservedCursorEq {E : Type} (reserve : Reservations E) :
    reservedCursor reserve = vectorCursor (permissions reserve) := by
  have eq : reservedPush reserve = vectorPush (permissions reserve) := by
    funext s slot
    unfold reservedPush vectorPush
    split
    · dsimp only
      rw [reservedStepEq _ _ _ (by simpa using ‹s.rev.length < Usize.max›)]
      rfl
    · rfl
  rw [reservedCursor,eq]
  rfl

end ReceiptWire
end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
