import HistoryMode
namespace PersistCollectionsProofKernel.HistoryScores
open Aeneas Aeneas.Std Result
abbrev K := Std.U64
abbrev A := Std.Array (Option K) 3#usize
def get (a : A) (i : K) := (a.val[i.val]?).join

theorem read0 (a : A) : Std.Array.index_usize a 0#usize = ok (get a 0#u64) := by
  simp [Std.Array.index_usize,get]
theorem read1 (a : A) : Std.Array.index_usize a 1#usize = ok (get a 1#u64) := by
  simp [Std.Array.index_usize,get]
theorem read2 (a : A) : Std.Array.index_usize a 2#usize = ok (get a 2#u64) := by
  simp [Std.Array.index_usize,get]

open Maintenance.Allocator.Mutation.Recursive.HistoryGc
open HistoryMode (Mode Scores index first second third aligned typedTick)
open HistoryArray (Concrete)
open HistoryFeedback (Observation planned)
open ControllerStep (State)

def priced (a : A) (x : Sample) : Sample :=
  {x with water := estimate (get a 0#u64) 0#u64
          count := estimate (get a 1#u64) 1#u64
          trace := estimate (get a 2#u64) 2#u64}

theorem scores_spec (old : Mode) (a : A) (x : Sample) :
    ∃ s, history_gc.scores a x.files old = ok s ∧ aligned old s (priced a x) := by
  simp only [history_gc.scores,HistoryMode.slot_spec,read0,read1,read2,
    estimate_spec,cost_spec,bind_ok]
  refine ⟨_,rfl,?_⟩
  simp [aligned,first,second,third,priced]

theorem cheapest (old : Mode) (a : A) (x : Sample) :
    ∃ s m, history_gc.scores a x.files old = ok s ∧
      history_gc.select_mode old 2#u64 s = ok (m,true) ∧
      price (first s) (second s) (third s) (index m) =
        min (min (first s).val (second s).val) (third s).val := by
  obtain ⟨s,run,_⟩ := scores_spec old a x
  obtain ⟨m,call,low⟩ := HistoryMode.optimal old s
  exact ⟨s,m,run,call,low⟩

-- Gate zero bypasses scoring. Successful selection can still be held by
-- the controller, whose confirmation rule is distinct from optimality.
def scored (old : Mode) (pending : Option K) (changes : K) (a : A) (x : Sample)
    (success : Bool) : Result (State K × Option K) := do
  let gate ← history_gc.gate x.eligible x.gaps x.pins x.files
  if gate = 0#u64 then ok ((index old,pending,changes),none) else
    let s ← history_gc.scores a x.files old
    let p ← history_gc.policy x.files x.bytes x.budget x.growth x.eligible
    let choice ← history_gc.select_mode old gate s
    let best ← history_gc.slot choice.1
    let updated ← ControllerStep.step (index old,pending,changes) best choice.2 success
    ok (updated,if success then some p else none)

theorem controller (old : Mode) (pending : Option K) (changes : K)
    (a : A) (x : Sample) (success : Bool) :
    scored old pending changes a x success =
      controllerTick (index old,pending,changes) (priced a x) success := by
  obtain ⟨s,run,okScores⟩ := scores_spec old a x
  rw [← HistoryMode.integrated old pending changes _ s okScores]
  simp only [scored,typedTick,priced,run,bind_ok]

theorem retained (old : Mode) (pending : Option K) (changes : K) (a : A) (x : Sample) :
    scored old pending changes a x false = ok ((index old,pending,changes),none) := by
  rw [controller,failed_tick]

theorem chosen (old : Mode) (pending : Option K) (changes : K) (a : A) (x : Sample) :
    ∃ out, scored old pending changes a x true = ok out ∧
      decision out = model (priced a x) (index old) pending := by
  rw [controller]
  exact accepted_tick _ _

def tick (old : Mode) (c : Concrete) (o : Observation) : Result Concrete := do
  let a ← readSample o.window o.files
  let delta ← history_gc.difference a.files c.schedule.1
  let plan ← scored old c.control.2.1 c.control.2.2 c.costs
    {a with growth := delta, budget := c.schedule.2.2} true
  let time ← history_gc.elapsed o.elapsed
  let costs ← history_gc.observe_all c.costs (plan.2.map fun _ => plan.1.1) time.2 a.files
  let t ← HistoryFeedback.feedback c.schedule a o.removed time.1 plan.2.isSome
  ok ⟨plan.1,t,costs⟩

theorem tick_eq (old : Mode) (c : Concrete) (o : Observation)
    (active : c.control.1 = index old) :
    tick old c o = HistoryArray.run c o := by
  have state : (index old,c.control.2.1,c.control.2.2) = c.control := by
    rw [← active]
  simp only [tick,read_spec,difference_spec,controller,state,HistoryArray.run,
    HistoryFeedback.prepared_sample,bind_ok,priced,planned,HistoryFeedback.growth,
    HistoryFeedback.feedback,get,HistoryArray.read]

theorem remains (old : Mode) (p : Option K) (n : K) (x : Sample) :
    ∃ out m, controllerTick (index old,p,n) x true = ok out ∧ out.1.1 = index m := by
  simp only [controllerTick,gate_spec,bind_ok]
  generalize (if x.eligible > 0#u64 then 2#u64 else
    if x.gaps > 0#u64 ∧ x.pins > 0#u64 ∧ x.files > 0#u64 then 1#u64 else 0#u64) = gate
  split
  · exact ⟨_,old,rfl,rfl⟩
  · simp only [policy_spec,recommend,cost_spec,winner_spec,bind_ok]
    have best (b : Mode) (v : Bool) :
        ∃ m, (ControllerStep.transition (index old,p,n) (index b) v true).1 = index m := by
      unfold ControllerStep.transition
      split_ifs <;> first | exact ⟨old,rfl⟩ | exact ⟨b,rfl⟩
    split
    · simp only [bind_ok,ControllerStep.exact_step]
      obtain ⟨m,h⟩ := best .MarkAndSweep (decide (gate = 2#u64 ∨ index old = 2#u64))
      exact ⟨_,m,rfl,h⟩
    · obtain ⟨b,eq⟩ := HistoryMode.index_of_winner (index old)
        (score x.water x.files (decide (index old = 0#u64)))
        (score x.count x.files (decide (index old = 1#u64)))
        (score x.trace x.files (decide (index old = 2#u64)))
      simp only [bind_ok,ControllerStep.exact_step,← eq]
      obtain ⟨m,h⟩ := best b (decide (gate = 2#u64 ∨ index old = 2#u64))
      exact ⟨_,m,rfl,h⟩

theorem next_mode (old : Mode) (c d : Concrete) (o : Observation)
    (active : c.control.1 = index old) (valid : HistoryFeedback.Valid c.schedule) (run : HistoryArray.run c o = ok d) :
    ∃ m, d.control.1 = index m := by
  let a := planned ⟨c.control,c.schedule,HistoryArray.read c.costs⟩ o
  obtain ⟨plan,m,call,eq⟩ := remains old c.control.2.1 c.control.2.2 a
  rw [← active] at call
  obtain ⟨b,arr,_⟩ := HistoryArray.array_spec c.costs
    (HistoryFeedback.measurement ⟨c.control,c.schedule,HistoryArray.read c.costs⟩ o plan)
    (fun _ _ => rfl)
  simp only [HistoryFeedback.measurement] at arr
  simp only [HistoryArray.run,HistoryFeedback.prepared_sample,bind_ok] at run
  rw [call,bind_ok,elapsed_spec,bind_ok,arr,bind_ok] at run
  obtain ⟨t,h,_⟩ := HistoryFeedback.exact_feedback c.schedule valid a o.removed
    (Maintenance.Allocator.Mutation.Recursive.ReplicaCost.cap o.elapsed.val) plan.2.isSome
  rw [h,bind_ok] at run
  simp at run
  subst d
  exact ⟨m,eq⟩

open HistoryPublish (applyTicks)

inductive Executed : Concrete → List Observation → Concrete → Prop where
  | done (c) : Executed c [] c
  | more {c d last : Concrete} {o rest} (old : Mode) (active : c.control.1 = index old)
      (call : tick old c o = ok d) (tail : Executed d rest last) :
      Executed c (o::rest) last

theorem repeated {c : Concrete} {r : HistoryFeedback.Runtime}
    (rel : HistoryArray.Related c r) (valid : HistoryFeedback.Valid r.schedule)
    (old : Mode) (active : c.control.1 = index old) (obs : List Observation) :
    ∃ d s, Executed c obs d ∧ applyTicks HistoryFeedback.complete r obs = ok s ∧
      HistoryArray.Related d s ∧ HistoryFeedback.Valid s.schedule := by
  induction obs generalizing c r old with
  | nil => exact ⟨c,r,.done _,rfl,rel,valid⟩
  | cons o rest ih =>
    obtain ⟨d,s,h,k,e,v⟩ := HistoryArray.simulate rel valid o
    obtain ⟨m,next⟩ := next_mode old c d o active (by rw [rel.2.1]; exact valid) h
    obtain ⟨last,out,a,b,n,good⟩ := ih e v m next
    exact ⟨last,out,.more old active (by rw [tick_eq _ _ _ active,h]) a,
      by rw [applyTicks,k,bind_ok,b],n,good⟩

end PersistCollectionsProofKernel.HistoryScores
