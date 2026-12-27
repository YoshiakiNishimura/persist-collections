import ReplicaPageCallback
namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage
open scoped Classical
noncomputable section

abbrev Status := core.result.Result Unit Unit

def status (success : Bool) : Status :=
  if success then .Ok () else .Err ()

theorem slotsFrom (sink : replica.UnitSink Unit Unit) (good : Nat → Bool)
    (one : ∀ i : Index, replica.emit_unit sink () i = ok (status (good i.val),()))
    (w i : Index) (n : Nat) (bound : w.val = i.val + n) :
    replica.emit_slots_loop sink () w i =
      ok (status (decide (∀ j ∈ List.range' i.val n, good j = true)),()) := by
  induction n generalizing i with
  | zero =>
    have ge : ¬ i < w := not_lt.mpr (show w.val ≤ i.val by omega)
    unfold replica.emit_slots_loop
    rw [loop]
    simp [replica.emit_slots_loop.body,ge,status]
  | succ n ih =>
    have lt : i < w := show i.val < w.val by omega
    obtain ⟨j,incRun,eq⟩ := inc i (by have := w.hBounds; omega)
    unfold replica.emit_slots_loop
    rw [loop]
    cases g : good i.val with
    | false =>
      have step : replica.emit_slots_loop.body sink w () i =
          ok (ControlFlow.done (.Err (),())) := by
        simp [replica.emit_slots_loop.body,lt,one,g,status]
      simp [step,List.range'_succ,g,status]
    | true =>
      have step : replica.emit_slots_loop.body sink w () i =
          ok (ControlFlow.cont ((),j)) := by
        simp [replica.emit_slots_loop.body,lt,one,g,status,incRun]
      have tail := ih j (by omega)
      rw [eq] at tail
      simp only [step,bind_ok]
      rw [List.range'_succ]
      have iff : (∀ x ∈ i.val :: List.range' (i.val+1) n, good x = true) ↔ (∀ x ∈ List.range' (i.val+1) n, good x = true) := by simp [g]
      simp only [decide_eq_decide.mpr iff]
      exact tail

theorem slotsSpec (sink : replica.UnitSink Unit Unit) (good : Nat → Bool)
    (one : ∀ i : Index, replica.emit_unit sink () i = ok (status (good i.val),()))
    (five : Bool) :
    replica.emit_slots sink () five = ok
      (status (decide (∀ j ∈ List.range (width five).val, good j = true)),()) := by
  have run := slotsFrom sink good one (width five) 0#usize (width five).val (by simp)
  cases five <;> simpa [replica.emit_slots,width,List.range_eq_range'] using run

open ByteWrite (exactWrite)

def freshOK (a : FileAttempt) (frame : Buffer) : Bool :=
  a.created && (exactWrite a.events [] frame).choose && a.synced

def acceptedSlot (a : FileAttempt) (frame : Buffer) : Bool :=
  if a.linked then
    if a.loaded = some frame.val then true else a.removed && freshOK a frame
  else freshOK a frame

def unitSink (trace : Nat → FileAttempt) (frame : Buffer) : replica.UnitSink Unit Unit where
  link _ i := ok ((trace i.val).linked,())
  «matches» _ i := ok (decide ((trace i.val).loaded = some frame.val),())
  remove _ i := ok (status (trace i.val).removed,())
  write_sync _ i := ok (status (freshOK (trace i.val) frame),())

theorem unitSpec (trace : Nat → FileAttempt) (frame : Buffer) (i : Index) :
    replica.emit_unit (unitSink trace frame) () i =
      ok (status (acceptedSlot (trace i.val) frame),()) := by
  cases link : (trace i.val).linked <;> cases del : (trace i.val).removed <;>
    by_cases same : (trace i.val).loaded = some frame.val <;>
    simp [replica.emit_unit,unitSink,link,del,same,acceptedSlot,status]

theorem acceptedOutput (a : FileAttempt) (frame : Buffer)
    (accepted : acceptedSlot a frame = true) :
    emit a frame = ok (some frame.val) := by
  obtain ⟨rest,out,run,post⟩ := (exactWrite a.events [] frame).choose_spec
  unfold acceptedSlot freshOK at accepted
  unfold emit
  split
  next linked =>
    simp at linked
    rw [linked.2]
  next unlinked =>
    have good : ((!a.linked || a.removed) && a.created) = true ∧
        (exactWrite a.events [] frame).choose = true ∧ a.synced = true := by
      cases link : a.linked <;> by_cases same : a.loaded = some frame.val <;>
        simp [link,same] at accepted unlinked ⊢ <;> tauto
    rw [ite_eq_left good.1,run,bind_ok]
    simp [good.2.1,good.2.2] at post ⊢
    exact post

def damaged (frame : Buffer) (xs : List ReplicaVote.Item) : Nat :=
  (xs.filter fun x => decide (x.map (fun v => v.val) ≠ some frame.val)).length

theorem observedSlots (frame : Buffer) (trace : Nat → FileAttempt)
    (xs : List ReplicaVote.Item) (i : Nat)
    (all : ∀ j ∈ List.range' i xs.length, acceptedSlot (trace j) frame = true) :
    Emitted frame ((List.range' i xs.length).map trace) xs (damaged frame xs) := by
  induction xs generalizing i with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.length_cons,List.range'_succ] at all ⊢
    have first := acceptedOutput _ _ (all i (by simp))
    have tail := ih (i+1) (fun j hj => all j (List.mem_cons_of_mem _ hj))
    have count : damaged frame (x::xs) = damaged frame xs +
        if x.map (fun v => v.val) = some frame.val then 0 else 1 := by
      simp only [damaged,List.filter_cons,ne_eq,decide_eq_true_eq]
      split <;> simp_all
    rw [count,List.map_cons]
    exact .cons _ _ _ first tail

theorem slotSuccess (trace : Nat → FileAttempt) (frame : Buffer) (five : Bool) :
    replica.emit_slots (unitSink trace frame) () five = ok (.Ok (),()) ↔
      ∀ j ∈ List.range (width five).val, acceptedSlot (trace j) frame = true := by
  rw [slotsSpec _ (fun j => acceptedSlot (trace j) frame) (unitSpec trace frame),Result.ok.injEq]
  unfold status
  split <;> simp_all

theorem emittedSlots (trace : Nat → FileAttempt) (frame : Buffer) (five : Bool)
    (xs : List ReplicaVote.Item) (size : xs.length = (width five).val)
    (run : replica.emit_slots (unitSink trace frame) () five = ok (.Ok (),())) :
    Emitted frame ((List.range (width five).val).map trace) xs (damaged frame xs) := by
  have all := (slotSuccess trace frame five).mp run
  rw [← size,List.range_eq_range'] at all ⊢
  exact observedSlots _ _ _ _ all

theorem rejectedOutput (a : FileAttempt) (frame : Buffer)
    (failed : acceptedSlot a frame = false) :
    emit a frame = ok none := by
  obtain ⟨rest,out,run,_⟩ := (exactWrite a.events [] frame).choose_spec
  unfold acceptedSlot freshOK at failed
  unfold emit
  split
  next link =>
    simp at link
    simp [link.1,link.2] at failed
  next bad =>
    split
    next create =>
      have rejected : ((exactWrite a.events [] frame).choose && a.synced) = false := by
        cases link : a.linked <;> by_cases same : a.loaded = some frame.val <;>
          simp [link,same] at failed bad create ⊢ <;> tauto
      rw [run,bind_ok]
      simp only [uncurry,rejected,Bool.false_eq_true,ite_false]
    next => rfl

theorem slotFailure (trace : Nat → FileAttempt) (frame : Buffer) (five : Bool) :
    replica.emit_slots (unitSink trace frame) () five = ok (.Err (),()) ↔
      ∃ j ∈ List.range (width five).val, emit (trace j) frame = ok none := by
  have one (j : Nat) : emit (trace j) frame = ok none ↔ acceptedSlot (trace j) frame = false := by
    cases h : acceptedSlot (trace j) frame with
    | true => simp [acceptedOutput _ _ h]
    | false => simp [rejectedOutput _ _ h]
  rw [slotsSpec _ (fun j => acceptedSlot (trace j) frame) (unitSpec trace frame),Result.ok.injEq]
  simp only [one,status,decide_eq_true_eq]
  split <;> simp_all

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
