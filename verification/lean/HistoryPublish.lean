import ControllerStep
import HistoryDecision
import HistorySample

namespace PersistCollectionsProofKernel.HistoryPublish
open Aeneas Aeneas.Std Result ControllerStep

variable {T E I : Type}

theorem error (s : T) (e : E) :
    history_gc.publish s (.Err e) = ok (.Err e,s) := by rfl

theorem commit (s next : T) :
    history_gc.publish (E := E) s (.Ok next) = ok (.Ok (),next) := by rfl

-- A caller can retry after observing an error. Fresh successful inputs
-- may include effects of earlier partial sweeps. No filesystem rollback.
def replay (f : T → I → Result T) (s : T) :
    List (core.result.Result I E) → Result T
  | [] => ok s
  | .Err e :: rest => do
    let r ← history_gc.publish s (.Err e)
    replay f r.2 rest
  | .Ok i :: rest => do
    let next ← f s i
    let r ← history_gc.publish (E := E) s (.Ok next)
    replay f r.2 rest

def successful (events : List (core.result.Result I E)) :=
  events.filterMap fun event => match event with
    | .Ok i => some i
    | .Err _ => none

def applyTicks (f : T → I → Result T) (s : T) : List I → Result T
  | [] => ok s
  | i :: rest => do
    let next ← f s i
    applyTicks f next rest

theorem erase_errors (f : T → I → Result T) (s : T)
    (events : List (core.result.Result I E)) :
    replay f s events = applyTicks f s (successful events) := by
  induction events generalizing s with
  | nil => rfl
  | cons event rest ih =>
    cases event with
    | Err e => simp only [replay,error,bind_ok]; exact ih s
    | Ok i =>
      change replay f s (.Ok i :: rest) = applyTicks f s (i :: successful rest)
      simp only [replay,applyTicks,commit,bind_ok,ih]

theorem failures (f : T → I → Result T) (s : T) (es : List E) :
    replay f s (es.map core.result.Result.Err) = ok s := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [List.map_cons,replay,error,bind_ok,ih]

abbrev K := Std.U64

def choose (s : State K) (i : K × Bool) := step s i.1 i.2 true

theorem pending_retry (s : State K) (best : K) (diff : best ≠ s.1)
    (fresh : s.2.1 ≠ some best) (es : List E) :
    replay choose s (.Ok (best,true) ::
      (es.map core.result.Result.Err ++ [.Ok (best,true)])) =
      ok (best,none,inc s.2.2) := by
  have erased : successful (I := K × Bool)
      (es.map core.result.Result.Err ++ [.Ok (best,true)]) = [(best,true)] := by
    induction es with
    | nil => rfl
    | cons e es ih => exact ih
  rw [erase_errors]
  change applyTicks choose s ((best,true) :: successful
    (es.map core.result.Result.Err ++ [.Ok (best,true)])) = _
  rw [erased]
  simp only [applyTicks,choose,held s best diff fresh,bind_ok]
  rw [adopt (s.1,some best,s.2.2) best true diff (.inr rfl),bind_ok]

theorem switch_bound (s : State K) (events : List (core.result.Result (K × Bool) E)) :
    ∃ final, replay choose s events = ok final ∧
      s.2.2.val ≤ final.2.2.val ∧ final.2.2.val ≤ s.2.2.val + (successful events).length := by
  rw [erase_errors]
  generalize successful events = inputs
  induction inputs generalizing s with
  | nil => exact ⟨s,rfl,le_rfl,le_rfl⟩
  | cons i inputs ih =>
    obtain ⟨last,run,lower,upper⟩ := ih (transition s i.1 i.2 true)
    obtain ⟨lo,hi⟩ := monotone s i.1 i.2 true
    refine ⟨last,?_,le_trans lo lower,?_⟩
    · simp only [applyTicks,choose,exact_step,bind_ok]
      exact run
    · rw [List.length_cons]; omega

open PersistCollections.BPlusTree.Cow.Sessions (Values)
open PersistCollections.BPlusTree.Cow.Sessions.MVCC
open HistorySweep (Counts remaining)

-- An error can follow an arbitrary successful prefix. Feedback publication
-- is independent of the conflict check on the physically remaining log.
theorem partial_failure (old : T) (err : E)
    {p : Slice K} {settings : HistoryDecision.Settings}
    {xs pins o} (scan : HistoryPins.Scan xs pins o)
    {b : K} (busyPin : (b,false) ∈ xs)
    (len : Std.Usize) (size : len.val = pins.length)
    (sortRun : HistoryLazy.order pins len = ok (HistoryCounts.roots p))
    (room : pins.length + 1 < 2 ^ UScalarTy.Usize.numBits)
    {c final : Counts} {events} (run : HistoryDecision.Run p settings c events final)
    (initial : c.1.val ≤ settings.budget.val)
    (log : List Segment) (state : Values) (t : Trace) (q : Query t) :
    history_gc.publish old (.Err err) = ok (.Err err,old) ∧
    final.1.val ≤ settings.budget.val ∧
    (HistoryValid state (((needed b.val (remaining events log)).filter
      (intersects q)).map Segment.rows) t ↔
      Valid state (current state ((needed b.val log).map Segment.rows)) t) := by
  obtain ⟨_,bound,_,same⟩ := HistoryDecision.endToEnd scan busyPin len size sortRun room
    run initial log state t q
  exact ⟨error old err,bound,same⟩

open Maintenance.Allocator.Mutation.Recursive.HistoryGc

structure Input where
  window : Window
  files : List FileObservation
  measurement : Measurement
  budget : K

def updateControl (s : State K) (i : Input) : Result (State K) := do
  let out ← directoryTick i.window i.files s i.measurement i.budget true
  ok out.1

def specified (s : State K) (i : Input) : Result (State K) := do
  let out ← controllerTick s (nextInput i.measurement (sampleOf i.window i.files) i.budget) true
  ok out.1

theorem measured_replay (s : State K) (events : List (core.result.Result Input E)) :
    replay updateControl s events = applyTicks specified s (successful events) := by
  have same : updateControl = specified := by
    funext state input
    simp only [updateControl,specified,directory_spec]
  rw [erase_errors,same]

-- Retrying with the same successful observation gives exactly the choice
-- computed from the pre-error state, even after any number of failures.
theorem measured_retry (s : State K) (es : List E) (i : Input) :
    ∃ out, replay updateControl s (es.map core.result.Result.Err ++ [.Ok i]) = ok out.1 ∧
      decision out = model (nextInput i.measurement (sampleOf i.window i.files) i.budget)
        s.1 s.2.1 := by
  obtain ⟨out,call,correct⟩ := directory_choice i.window i.files s i.measurement i.budget
  refine ⟨out,?_,correct⟩
  induction es with
  | nil => simp only [List.map_nil,List.nil_append,replay,updateControl,call,commit,bind_ok]
  | cons e es ih =>
    simp only [List.map_cons,List.cons_append,replay,error,bind_ok]
    exact ih

end PersistCollectionsProofKernel.HistoryPublish
