import HistoryFeedback

namespace PersistCollectionsProofKernel.HistoryArray
open Aeneas Aeneas.Std Result
abbrev K := Std.U64
abbrev Costs := Std.Array (Option K) 3#usize

def read (a : Costs) (i : K) : Option K := (a.val[i.val]?).join

theorem len (a : Costs) : a.val.length = 3 := by simp

theorem usable (i : K) (h : i.val < 3) :
    (UScalar.cast .Usize i).val = i.val := by
  rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt]
  scalar_tac

theorem selected (a : Costs) (i us files : K) (h : i.val < 3)
    (v : Option K) (call : history_gc.observe (read a i) true us files = ok v) :
    ∃ b, history_gc.observe_all a (some i) us files = ok b ∧
      ∀ j : K, read b j = if i = j then v else read a j := by
  have hi : i.val < a.val.length := by rw [len]; exact h
  have lt : i < 3#u64 := h
  have cast := usable i h
  have get : a.val[i.val]? = some (read a i) := by
    simp [read,List.getElem?_eq_getElem hi]
  simp only [history_gc.observe_all,lt,↓reduceIte,lift,bind_ok]
  simp [Std.Array.index_usize,Std.Array.update,cast,get,call]
  intro j
  have eq : i.val = j.val ↔ i = j :=
    ⟨fun e => UScalar.eq_of_val_eq e, fun e => congrArg UScalar.val e⟩
  simp [read,List.getElem?_set,eq]
  split <;> rfl

theorem outside (a : Costs) (i us files : K) (h : 3 ≤ i.val) :
    history_gc.observe_all a (some i) us files = ok a := by
  have notLt : ¬ i < 3#u64 := Nat.not_lt.mpr h
  simp [history_gc.observe_all,notLt]

theorem idle (a : Costs) (us files : K) :
    history_gc.observe_all a none us files = ok a := by rfl

inductive Mode where
  | watermark | references | trace
  deriving DecidableEq

def slot : Mode → K
  | .watermark => 0#u64
  | .references => 1#u64
  | .trace => 2#u64

theorem injective : Function.Injective slot := by
  intro a b
  cases a <;> cases b <;> decide

theorem range (i : K) : (∃ m, slot m = i) ↔ i.val < 3 := by
  constructor
  · rintro ⟨m,rfl⟩; cases m <;> decide
  · intro h
    have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases this with h0|h1|h2
    · exact ⟨.watermark,by apply UScalar.eq_of_val_eq; exact h0.symm⟩
    · exact ⟨.references,by apply UScalar.eq_of_val_eq; exact h1.symm⟩
    · exact ⟨.trace,by apply UScalar.eq_of_val_eq; exact h2.symm⟩

open Maintenance.Allocator.Mutation.Recursive.HistoryGc
open Maintenance.Allocator.Mutation.Recursive.ReplicaCost (cap)
open HistoryFeedback (Runtime Observation complete planned measurement Valid prepared_sample exact_feedback)
open ControllerStep (State)

def Represents (a : Costs) (cost : K → Option K) :=
  ∀ i : K, i.val < 3 → read a i = cost i

theorem array_spec (a : Costs) (x : Measurement) (prior : Represents a x.prior) :
    ∃ b, history_gc.observe_all a x.sampled (cap (x.ns.val / 1000)) x.files = ok b ∧
      Represents b (cell x) := by
  cases sample : x.sampled with
  | none =>
    refine ⟨a,idle _ _ _,?_⟩
    intro j hj
    rw [untouched x j (by simp [sample])]
    exact prior j hj
  | some i =>
    by_cases h : i.val < 3
    · obtain ⟨b,call,result⟩ := selected a i (cap (x.ns.val / 1000)) x.files h _
        (observe_spec _ true _ _)
      refine ⟨b,call,?_⟩
      intro j hj
      rw [result]
      by_cases eq : i = j
      · subst j
        simp [cell,sample,prior i h]
      · rw [untouched x j (by simp [sample,eq]),ite_eq_right eq,prior j hj]
    · refine ⟨a,outside _ _ _ _ (by omega),?_⟩
      intro j hj
      have ne : i ≠ j := by intro eq; subst j; contradiction
      rw [untouched x j (by simp [sample,ne])]
      exact prior j hj

-- A concrete tick reads and writes a fixed array. The three valid inputs
-- to the planner are determined by the slot map above.
structure Concrete where
  control : State K
  schedule : HistoryFeedback.Schedule
  costs : Costs

def Related (c : Concrete) (r : Runtime) :=
  c.control = r.control ∧ c.schedule = r.schedule ∧ Represents c.costs r.costs

def run (c : Concrete) (o : Observation) : Result Concrete := do
  let a ← HistoryFeedback.prepare ⟨c.control,c.schedule,read c.costs⟩ o
  let plan ← controllerTick c.control a true
  let time ← history_gc.elapsed o.elapsed
  let costs ← history_gc.observe_all c.costs (plan.2.map fun _ => plan.1.1) time.2 a.files
  let t ← HistoryFeedback.feedback c.schedule a o.removed time.1 plan.2.isSome
  ok ⟨plan.1,t,costs⟩

theorem simulate {c : Concrete} {r : Runtime} (rel : Related c r)
    (valid : Valid r.schedule) (o : Observation) :
    ∃ d s, run c o = ok d ∧ complete r o = ok s ∧ Related d s ∧ Valid s.schedule := by
  obtain ⟨ctl,sch,cost⟩ := rel
  have eq : planned ⟨c.control,c.schedule,read c.costs⟩ o = planned r o := by
    simp only [planned,sch,cost 0#u64 (by decide),cost 1#u64 (by decide),cost 2#u64 (by decide)]
  obtain ⟨plan,call,_⟩ := accepted_tick r.control (planned r o)
  obtain ⟨b,arr,repr⟩ := array_spec c.costs (measurement r o plan) cost
  obtain ⟨t,step,v,_⟩ := exact_feedback r.schedule valid (planned r o) o.removed
    (cap o.elapsed.val) plan.2.isSome
  refine ⟨⟨plan.1,t,b⟩,⟨plan.1,t,cell (measurement r o plan)⟩,?_,?_,⟨rfl,rfl,repr⟩,v⟩
  · simp only [measurement] at arr
    simp only [run,prepared_sample,eq,bind_ok]
    rw [ctl,call,bind_ok,elapsed_spec,bind_ok,arr,bind_ok,sch,step,bind_ok]
  · simp only [complete,prepared_sample,call,elapsed_spec,step,bind_ok]

open HistoryPublish (applyTicks)

theorem repeated {c : Concrete} {r : Runtime} (rel : Related c r)
    (valid : Valid r.schedule) (observations : List Observation) :
    ∃ d s, applyTicks run c observations = ok d ∧
      applyTicks complete r observations = ok s ∧ Related d s ∧ Valid s.schedule := by
  induction observations generalizing c r with
  | nil => exact ⟨c,r,rfl,rfl,rel,valid⟩
  | cons o rest ih =>
    obtain ⟨d,s,h,k,e,v⟩ := simulate rel valid o
    obtain ⟨last,out,a,b,next,good⟩ := ih e v
    exact ⟨last,out,by rw [applyTicks,h,bind_ok,a],
      by rw [applyTicks,k,bind_ok,b],next,good⟩

-- Intermediate contention may change the timer. It cannot change the
-- predicted costs or selected strategy for the same completed samples.
theorem mixed {c : Concrete} {r : Runtime} (rel : Related c r)
    (valid : Valid r.schedule) (events : List HistoryFeedback.Event) :
    ∃ d s, applyTicks run c (HistoryFeedback.successes events) = ok d ∧
      applyTicks HistoryFeedback.advance r events = ok s ∧
      d.control = s.control ∧ d.schedule.1 = s.schedule.1 ∧
      d.schedule.2.2 = s.schedule.2.2 ∧ Represents d.costs s.costs := by
  obtain ⟨d,t,dc,tc,⟨ctrl,sch,cost⟩,_⟩ := repeated rel valid (HistoryFeedback.successes events)
  obtain ⟨s,u,sc,uc,_,_,same⟩ := HistoryFeedback.replay r valid events
  rw [tc] at uc
  have eq : t = u := by simpa using uc
  subst u
  obtain ⟨a,b,v,e⟩ := same
  exact ⟨d,s,dc,sc,ctrl.trans a.symm,by rw [sch,b],by rw [sch,v],by rw [e]; exact cost⟩

end PersistCollectionsProofKernel.HistoryArray
