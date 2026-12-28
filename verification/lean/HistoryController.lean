import HistoryForecast
import ControllerStep

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.HistoryGc
open Aeneas Aeneas.Std Result
open ReplicaCost (K)
open PersistCollectionsProofKernel.ControllerStep (State step exact_step transition failure)
open PersistCollections.BPlusTree.Cow.Sessions (Values)
open PersistCollections.BPlusTree.Cow.Sessions.MVCC
open PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection

-- Run the generic extracted controller with the GC selector's inputs.
def controllerTick (s : State K) (x : Sample) (success : Bool) :
    Result (State K × Option K) := do
  let gate ← history_gc.gate x.eligible x.gaps x.pins x.files
  if gate = 0#u64 then ok (s,none) else
    let p ← history_gc.policy x.files x.bytes x.budget x.growth x.eligible
    let best ← if gate = 1#u64 then ok 2#u64 else recommend s.1 x.files x.water x.count x.trace
    let updated ← ControllerStep.step s best (decide (gate = 2#u64 ∨ s.1 = 2#u64)) success
    ok (updated,if success then some p else none)

def decision (out : State K × Option K) := out.2.map fun p => (out.1.1,p)

theorem failed_tick (s : State K) (x : Sample) :
    controllerTick s x false = ok (s,none) := by
  simp only [controllerTick,gate_spec,policy_spec,recommend,cost_spec,winner_spec,bind_ok]
  split <;> [skip;split] <;> simp [ControllerStep.failure,bind_ok]

theorem accepted_tick (s : State K) (x : Sample) :
    ∃ out, controllerTick s x true = ok out ∧ decision out = model x s.1 s.2.1 := by
  simp only [controllerTick,gate_spec,policy_spec,recommend,cost_spec,winner_spec,bind_ok,model]
  split <;> [skip; split] <;> simp [exact_step,bind_ok] <;> simp [transition,decision]
  all_goals split <;> simp_all

def measuredTick (s : State K) (x : Measurement) (next : Sample) (budget : K)
    (success : Bool) : Result (State K × Option K) := do
  let b ← nextBudget x budget
  let y ← forecast x next
  controllerTick s {y with budget := b} success

theorem measured_spec (s : State K) (x : Measurement) (next : Sample)
    (budget : K) (success : Bool) :
    measuredTick s x next budget success = controllerTick s (nextInput x next budget) success := by
  obtain ⟨k,h,v⟩ := next_budget_spec x budget
  simp only [measuredTick,h,forecast_spec,bind_ok,nextInput,← v,cap_eq]

theorem measured_failure (s : State K) (x : Measurement) (next : Sample) (budget : K) :
    measuredTick s x next budget false = ok (s,none) := by
  rw [measured_spec,failed_tick]

theorem measured_equivalent {b : Nat} {full kept : List Segment}
    (prior : Adaptive b full kept) (x : Measurement) (next : Sample)
    (budget : K) (c : State K) (now : Nat) (pins chain : List Nat)
    (retain : K → Nat → Bool) (sorted : chain.Pairwise (· > ·)) (live : b ∈ pins)
    (complete : ∀ z ∈ kept, b ≤ z.base → z.base ∈ chain)
    (s : Values) (t : Trace) (q : Query t) :
    ∃ out, measuredTick c x next budget true = ok out ∧
      nextDecision x next budget c.1 c.2.1 = ok (decision out) ∧
      (HistoryValid s (((needed b (executeTick (decision out) now pins chain retain kept)).filter
        (intersects q)).map Segment.rows) t ↔
        Valid s (current s ((needed b full).map Segment.rows)) t) := by
  rw [measured_spec,next_decision_spec]
  obtain ⟨out,h,e⟩ := accepted_tick c (nextInput x next budget)
  refine ⟨out,h,?_,?_⟩
  · rw [e]
  · rw [e]
    exact tick_equivalent prior _ _ _ now pins chain retain sorted live complete s t q

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.HistoryGc
