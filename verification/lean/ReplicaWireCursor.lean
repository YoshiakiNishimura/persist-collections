import ReplicaWireLoop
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
-- Model only the adapter methods. Control flow is the extracted Rust loop.
abbrev SlotsOut := List (Option Word)
abbrev CanPush := SlotsOut → Option Word → Bool
structure State where
  bytes : Bytes
  rev : SlotsOut
  failed : Bool

def cursor (allow : CanPush) : replica.ReceiptCursor State where
  next_tag s := match s.bytes with
    | [] => ok (none,s)
    | b::bs => ok (some (b,sizeOfTail bs),{s with bytes := bs})
  word s := do
    if s.bytes.length < 8 then ok (none,s) else
      let n ← assemble (s.bytes.take 8)
      ok (n,{s with bytes := s.bytes.drop 8})
  push_slot s x := if allow s.rev x then ok (true,{s with rev := x::s.rev})
    else ok (false,{s with failed := true})

def execute (allow : CanPush) (fuel : Std.Usize) (bs : Bytes) (acc : SlotsOut) :=
  replica.receipt_body_loop (cursor allow) ⟨bs,acc,false⟩ fuel

theorem decExists (fuel : Std.Usize) (pos : 0 < fuel.val) :
    ∃ k, fuel - 1#usize = ok k ∧ k.val + 1 = fuel.val := by
  have spec : fuel - 1#usize ⦃ k => k.val + 1 = fuel.val ⦄ := by
    step
    scalar_tac
  cases e : fuel - 1#usize <;> simp_all

theorem emptyBody (allow : CanPush) (f : Std.Usize) (acc : SlotsOut) :
    execute allow f [] acc = ok (false,⟨[],acc,false⟩) := by
  unfold execute replica.receipt_body_loop
  rw [loop]
  simp [replica.receipt_body_loop.body,cursor]

theorem rejectTag (allow : CanPush) (f : Std.Usize) (acc : SlotsOut) (b : Std.U8) (bs : Bytes)
    (bad : replica.receipt_tag b (sizeOfTail bs) (decide (f = 0#usize)) = ok none) :
    execute allow f (b::bs) acc = ok (false,⟨bs,acc,false⟩) := by
  unfold execute replica.receipt_body_loop
  rw [loop]
  simp [replica.receipt_body_loop.body,cursor,bad]

def pushed (allow : CanPush) (k : Std.Usize) (bs : Bytes) (acc : SlotsOut) (x : Option Word) :=
  if allow acc x then execute allow k bs (x::acc) else ok (false,⟨bs,acc,true⟩)

theorem endStep (allow : CanPush) (f : Std.Usize) (acc : SlotsOut) :
    replica.receipt_body_loop.body (cursor allow) ⟨[255#u8],acc,false⟩ f =
      ok (.done (true,⟨[],acc,false⟩)) := by
  simp [replica.receipt_body_loop.body,cursor,tagSpec,sizeOfTail]
  split <;> first | rfl | contradiction

theorem endBody (allow : CanPush) (f : Std.Usize) (acc : SlotsOut) :
    execute allow f [255#u8] acc = ok (true,⟨[],acc,false⟩) := by
  unfold execute replica.receipt_body_loop
  rw [loop]
  simp [endStep]

theorem pushStep (allow : CanPush) (f k : Std.Usize) (acc : SlotsOut) (bs : Bytes)
    (pos : f ≠ 0#usize) (dec : f - 1#usize = ok k) :
    replica.receipt_body_loop.body (cursor allow) ⟨0#u8::bs,acc,false⟩ f =
      ok (if allow acc none then .cont (⟨bs,none::acc,false⟩,k)
          else .done (false,⟨bs,acc,true⟩)) := by
  cases h : allow acc none <;>
    simp [replica.receipt_body_loop.body,cursor,tagSpec,pos,dec,h] <;>
    split <;> first | rfl | contradiction

theorem pushEmpty (allow : CanPush) (f k : Std.Usize) (acc : SlotsOut) (bs : Bytes)
    (pos : f ≠ 0#usize) (dec : f - 1#usize = ok k) :
    execute allow f (0#u8::bs) acc = pushed allow k bs acc none := by
  unfold execute replica.receipt_body_loop
  rw [loop]
  cases h : allow acc none <;>
    simp [pushStep allow f k acc bs pos dec,h,pushed,execute,replica.receipt_body_loop]
theorem wordStep (allow : CanPush) (f k : Std.Usize) (acc : SlotsOut) (bs : Bytes)
    (pos : f ≠ 0#usize) (dec : f - 1#usize = ok k) (fit : bs.length ≤ Usize.max)
    (len : 8 ≤ bs.length) (n : Word) (eq : assemble (bs.take 8) = ok (some n)) :
    replica.receipt_body_loop.body (cursor allow) ⟨1#u8::bs,acc,false⟩ f =
      ok (if allow acc (some n) then .cont (⟨bs.drop 8,some n::acc,false⟩,k)
          else .done (false,⟨bs.drop 8,acc,true⟩)) := by
  have length : (sizeOfTail bs).val = bs.length := by simp [sizeOfTail,min_eq_right fit]
  cases h : allow acc (some n) <;>
    simp [replica.receipt_body_loop.body,cursor,tagSpec,pos,dec,h,length,len,Nat.not_lt.mpr len,eq] <;>
    split <;> first | rfl | contradiction

theorem pushWord (allow : CanPush) (f k : Std.Usize) (acc : SlotsOut) (bs : Bytes)
    (pos : f ≠ 0#usize) (dec : f - 1#usize = ok k) (fit : bs.length ≤ Usize.max)
    (len : 8 ≤ bs.length) :
    execute allow f (1#u8::bs) acc =
      pushed allow k (bs.drop 8) acc (some (ReplicaCost.cap (number (bs.take 8)))) := by
  obtain ⟨n,eq,val⟩ := assembleEq (bs.take 8) (by simp)
  have capEq : ReplicaCost.cap (number (bs.take 8)) = n := by
    apply UScalar.eq_of_val_eq
    rw [← val]
    simp [ReplicaCost.cap,min_eq_right (show n.val ≤ 18446744073709551615 by scalar_tac)]
  unfold execute replica.receipt_body_loop
  rw [loop]
  cases h : allow acc (some n) <;>
    simp [wordStep allow f k acc bs pos dec fit len n eq,h,pushed,execute,
      replica.receipt_body_loop,capEq]

def outcome (allow : CanPush) : Nat → Bytes → SlotsOut → Bool × State
  | _,[],acc => (false,⟨[],acc,false⟩)
  | fuel,b::bs,acc =>
    if b = 255#u8 ∧ bs = [] then (true,⟨[],acc,false⟩)
    else match fuel with
    | 0 => (false,⟨bs,acc,false⟩)
    | k+1 =>
      if b = 0#u8 then
        if allow acc none then outcome allow k bs (none::acc)
        else (false,⟨bs,acc,true⟩)
      else if b = 1#u8 ∧ 8 ≤ bs.length then
        let x := some (ReplicaCost.cap (number (bs.take 8)))
        if allow acc x then outcome allow k (bs.drop 8) (x::acc)
        else (false,⟨bs.drop 8,acc,true⟩)
      else (false,⟨bs,acc,false⟩)

theorem executeEq (allow : CanPush) (k : Nat) (f : Std.Usize) (size : f.val = k)
    (bs : Bytes) (fit : bs.length ≤ Usize.max) (acc : SlotsOut) :
    execute allow f bs acc = ok (outcome allow k bs acc) := by
  induction k generalizing f bs acc with
  | zero =>
    cases bs with
    | nil => exact emptyBody _ _ _
    | cons b bs =>
      have len : (sizeOfTail bs).val = bs.length := by
        simp [sizeOfTail,min_eq_right (show bs.length ≤ Usize.max by simp at fit; omega)]
      have z : f = 0#usize := by scalar_tac
      by_cases term : b = 255#u8 ∧ bs = []
      · rcases term with ⟨rfl,rfl⟩; simpa [outcome] using endBody allow f acc
      · simp only [outcome,ite_eq_right term]
        apply rejectTag
        simp [tagSpec,z,len,term]
  | succ k ih =>
    cases bs with
    | nil => exact emptyBody _ _ _
    | cons b bs =>
      have small : bs.length ≤ Usize.max := by simp at fit; omega
      have len : (sizeOfTail bs).val = bs.length := by simp [sizeOfTail,min_eq_right small]
      have pos : f ≠ 0#usize := by scalar_tac
      obtain ⟨d,dec,dk⟩ := decExists f (by omega)
      have ds : d.val = k := by omega
      by_cases term : b = 255#u8 ∧ bs = []
      · rcases term with ⟨rfl,rfl⟩; simpa [outcome] using endBody allow f acc
      by_cases empty : b = 0#u8
      · subst b
        rw [pushEmpty _ _ _ _ _ pos dec]
        cases h : allow acc none <;> simp [outcome,pushed,h,ih d ds bs small]
      by_cases valid : b = 1#u8 ∧ 8 ≤ bs.length
      · rcases valid with ⟨rfl,h⟩
        rw [pushWord _ _ _ _ _ pos dec small h]
        have next := ih d ds (bs.drop 8) (by simp; omega)
        cases a : allow acc (some (ReplicaCost.cap (number (bs.take 8)))) <;>
          simp [outcome,pushed,h,a,next]
      · simp only [outcome,ite_eq_right term,ite_eq_right empty,ite_eq_right valid]
        apply rejectTag
        simp [tagSpec,pos,len,term,empty,valid]

def visible (result : Bool × State) : Option SlotsOut :=
  if result.1 then some result.2.rev.reverse else none

theorem outcomeLaw (allow : CanPush) (fuel : Nat) (bs : Bytes) (acc : SlotsOut) :
    let result := outcome allow fuel bs acc
    (result.2.failed = true → result.1 = false ∧ ∃ x, allow result.2.rev x = false) ∧
    (result.2.failed = false →
      visible result = (parse fuel bs).map (acc.reverse ++ ·)) := by
  induction fuel generalizing bs acc with
  | zero =>
    cases bs with
    | nil => simp [outcome,visible,parse]
    | cons b bs =>
      by_cases h : b = 255#u8 <;> cases bs <;> simp [outcome,visible,parse,h]
  | succ k ih =>
    cases bs with
    | nil => simp [outcome,visible,parse]
    | cons b bs =>
      by_cases term : b = 255#u8
      · cases bs <;> simp [outcome,visible,parse,term]
      by_cases empty : b = 0#u8
      · cases push : allow acc none
        · simp [outcome,parse,empty,push]
          exact ⟨none,push⟩
        · simpa [outcome,parse,empty,push,Function.comp_def] using ih bs (none::acc)
      by_cases valid : b = 1#u8 ∧ 8 ≤ bs.length
      · let x := some (ReplicaCost.cap (number (bs.take 8)))
        cases push : allow acc x
        · simp [outcome,parse,valid,show allow acc (some (ReplicaCost.cap (number (bs.take 8)))) = false from push]
          exact ⟨x,push⟩
        · simpa [outcome,parse,term,empty,valid,show allow acc (some (ReplicaCost.cap
            (number (bs.take 8)))) = true from push,x,Function.comp_def] using
            ih (bs.drop 8) (x::acc)
      · simp [outcome,visible,parse,term,empty,valid]

theorem extractedBody (allow : CanPush) (fuel : Std.Usize) (bs : Bytes)
    (fit : bs.length ≤ Usize.max) :
    ∃ result, replica.receipt_body (cursor allow) ⟨bs,[],false⟩ fuel = ok result ∧
      (result.2.failed = true → result.1 = false ∧ ∃ x, allow result.2.rev x = false) ∧
      (result.2.failed = false → visible result = parse fuel.val bs) := by
  refine ⟨_,executeEq allow _ fuel rfl bs fit [],?_⟩
  simpa using outcomeLaw allow fuel.val bs []

theorem allocatedBody (fuel : Std.Usize) (bs : Bytes) (fit : bs.length ≤ Usize.max) :
    ∃ result, replica.receipt_body (cursor (fun _ _ => true)) ⟨bs,[],false⟩ fuel = ok result ∧
      result.2.failed = false ∧ visible result = parse fuel.val bs := by
  obtain ⟨r,eq,fail,pass⟩ := extractedBody (fun _ _ => true) fuel bs fit
  have good : r.2.failed = false := by simpa using fail
  exact ⟨r,eq,good,pass good⟩

end ReceiptWire
end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
