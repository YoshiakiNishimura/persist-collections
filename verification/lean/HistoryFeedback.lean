import HistoryBusy

namespace PersistCollectionsProofKernel.HistoryFeedback
open Aeneas Aeneas.Std Result
open Maintenance.Allocator.Mutation.Recursive.HistoryGc
open Maintenance.Allocator.Mutation.Recursive.ReplicaCost (K cap)
open Maintenance.Allocator.Mutation.Recursive.Planner (bound)
open ControllerStep (State)
open HistoryPublish (applyTicks)

abbrev Schedule := K × K × K
def Valid (s : Schedule) :=
  HistoryBusy.Valid s.2.1 ∧ 1 ≤ s.2.2.val ∧ s.2.2.val ≤ 256

def growth (s : Schedule) (a : Sample) := cap (a.files.val - s.1.val)

def feedback (s : Schedule) (a : Sample) (removed ns : K) (measured : Bool) :=
  history_gc.feedback s (a.files,a.eligible,a.bytes) removed ns measured

/-- The delay uses the incoming baseline, while the new baseline depends
    only on this observation and the successful removals. -/
theorem exact_feedback (s : Schedule) (valid : Valid s) (a : Sample)
    (removed ns : K) (measured : Bool) :
    ∃ t, feedback s a removed ns measured = ok t ∧ Valid t ∧
      t.1.val = a.files.val - removed.val ∧
      history_gc.delay s.2.1 removed ns a.eligible a.bytes (growth s a) = ok t.2.1 ∧
      (if measured then history_gc.budget s.2.2 removed ns else ok s.2.2) = ok t.2.2 := by
  obtain ⟨lo,blo,bhi⟩ := valid
  obtain ⟨wait,delay,good⟩ :=
    delay_bounds s.2.1 removed ns a.eligible a.bytes (growth s a) lo.1
  have base : (cap (a.files.val - removed.val)).val = a.files.val - removed.val := by
    simp only [cap,UScalar.ofNatCore_val_eq]
    exact min_eq_right (le_trans (Nat.sub_le _ _) (bound _))
  unfold growth at delay
  cases measured with
  | false =>
    refine ⟨(cap (a.files.val - removed.val),wait,s.2.2),?_,⟨good,blo,bhi⟩,base,delay,rfl⟩
    simp only [feedback,history_gc.feedback,uncurry,difference_spec,delay,bind_ok,Bool.false_eq_true,↓reduceIte]
  | true =>
    obtain ⟨b,call,v⟩ := budget_bounds s.2.2 removed ns blo bhi
    refine ⟨(cap (a.files.val - removed.val),wait,b),?_,⟨good,v⟩,base,delay,call⟩
    simp only [feedback,history_gc.feedback,uncurry,difference_spec,delay,call,bind_ok,↓reduceIte]

structure Runtime where
  control : State K
  schedule : Schedule
  costs : K → Option K

structure Observation where
  window : Window
  files : List FileObservation
  removed : K
  elapsed : Std.U128

def prepare (r : Runtime) (o : Observation) : Result Sample := do
  let a ← readSample o.window o.files
  let delta ← history_gc.difference a.files r.schedule.1
  let w ← history_gc.estimate (r.costs 0#u64) 0#u64
  let c ← history_gc.estimate (r.costs 1#u64) 1#u64
  let m ← history_gc.estimate (r.costs 2#u64) 2#u64
  ok { a with growth := delta, budget := r.schedule.2.2, water := w, count := c, trace := m }

def planned (r : Runtime) (o : Observation) : Sample :=
  let a := sampleOf o.window o.files
  { a with growth := growth r.schedule a, budget := r.schedule.2.2,
           water := estimate (r.costs 0#u64) 0#u64, count := estimate (r.costs 1#u64) 1#u64,
           trace := estimate (r.costs 2#u64) 2#u64 }

theorem prepared_sample (r : Runtime) (o : Observation) :
    prepare r o = ok (planned r o) := by
  simp only [prepare,planned,growth,read_spec,difference_spec,estimate_spec,bind_ok]

def measurement (r : Runtime) (o : Observation) (plan : State K × Option K) : Measurement :=
  ⟨o.elapsed,(planned r o).files,o.removed,plan.2.map (fun _ => plan.1.1),r.costs⟩

def complete (r : Runtime) (o : Observation) : Result Runtime := do
  let a ← prepare r o
  let plan ← controllerTick r.control a true
  let time ← history_gc.elapsed o.elapsed
  let t ← feedback r.schedule a o.removed time.1 plan.2.isSome
  ok ⟨plan.1,t,cell (measurement r o plan)⟩

theorem completed (r : Runtime) (valid : Valid r.schedule) (o : Observation) :
    ∃ next plan, complete r o = ok next ∧ Valid next.schedule ∧
      next.schedule.1.val = (planned r o).files.val - o.removed.val ∧
      decision plan = model (planned r o) r.control.1 r.control.2.1 ∧
      next.control = plan.1 ∧
      (plan.2 = none → next.schedule.2.2 = r.schedule.2.2) ∧
      ∀ i, history_gc.observe (r.costs i)
        (decide ((measurement r o plan).sampled = some i))
        (cap (o.elapsed.val / 1000)) (planned r o).files = ok (next.costs i) := by
  obtain ⟨plan,call,correct⟩ := accepted_tick r.control (planned r o)
  obtain ⟨t,run,v,base,_,budget⟩ := exact_feedback r.schedule valid (planned r o)
    o.removed (cap o.elapsed.val) plan.2.isSome
  refine ⟨⟨plan.1,t,cell (measurement r o plan)⟩,plan,?_,v,base,correct,rfl,?_,?_⟩
  · simp only [complete,prepared_sample,call,elapsed_spec,run,bind_ok]
  · intro h
    simp [h] at budget
    exact budget.symm
  · intro i
    rw [observe_spec]
    rfl

inductive Event where
  | failed
  | busy
  | success (o : Observation)

def advance (r : Runtime) : Event → Result Runtime
  | .failed => do
    let out ← history_gc.publish r (.Err ())
    ok out.2
  | .busy => do
    let wait ← history_gc.busy_delay r.schedule.2.1
    let out ← history_gc.publish (E := Unit) r
      (.Ok {r with schedule := (r.schedule.1,wait,r.schedule.2.2)})
    ok out.2
  | .success o => do
    let next ← complete r o
    let out ← history_gc.publish (E := Unit) r (.Ok next)
    ok out.2

-- Removing busy ticks changes the timer, but cannot affect decisions on
-- the same successful observations. In particular the next forecast sees
-- the same budget, file baseline and per-strategy cost cells.
def Same (a b : Runtime) :=
  a.control = b.control ∧ a.schedule.1 = b.schedule.1 ∧
  a.schedule.2.2 = b.schedule.2.2 ∧ a.costs = b.costs

theorem same_plan {a b : Runtime} (same : Same a b) (o : Observation) :
    planned a o = planned b o := by
  obtain ⟨_,prev,budget,costs⟩ := same
  simp only [planned,growth,prev,budget,costs]

theorem coupled {a b : Runtime} (va : Valid a.schedule) (vb : Valid b.schedule)
    (same : Same a b) (o : Observation) :
    ∃ x y, complete a o = ok x ∧ complete b o = ok y ∧
      Valid x.schedule ∧ Valid y.schedule ∧ Same x y := by
  have eq := same_plan same o
  obtain ⟨ctl,_,budget,costs⟩ := same
  obtain ⟨plan,call,_⟩ := accepted_tick b.control (planned b o)
  obtain ⟨t,run,v,base,_,bt⟩ := exact_feedback a.schedule va (planned b o)
    o.removed (cap o.elapsed.val) plan.2.isSome
  obtain ⟨u,run',v',base',_,bu⟩ := exact_feedback b.schedule vb (planned b o)
    o.removed (cap o.elapsed.val) plan.2.isSome
  rw [budget,bu] at bt
  have beq : u.2.2 = t.2.2 := by simpa using bt
  have meq : measurement a o plan = measurement b o plan := by
    simp only [measurement,eq,costs]
  refine ⟨⟨plan.1,t,cell (measurement a o plan)⟩,⟨plan.1,u,cell (measurement b o plan)⟩,
    ?_,?_,v,v',rfl,UScalar.eq_of_val_eq (base.trans base'.symm),beq.symm,congrArg cell meq⟩
  · simp only [complete,prepared_sample,eq,ctl,call,elapsed_spec,run,bind_ok]
  · simp only [complete,prepared_sample,call,elapsed_spec,run',bind_ok]

def successes (events : List Event) :=
  events.filterMap fun e => match e with
    | .success o => some o
    | _ => none

theorem mixed {a b : Runtime} (va : Valid a.schedule) (vb : Valid b.schedule)
    (same : Same a b) (events : List Event) :
    ∃ x y, applyTicks advance a events = ok x ∧
      applyTicks complete b (successes events) = ok y ∧
      Valid x.schedule ∧ Valid y.schedule ∧ Same x y := by
  induction events generalizing a b with
  | nil => exact ⟨a,b,rfl,rfl,va,vb,same⟩
  | cons event rest ih =>
    cases event with
    | failed =>
      simp only [applyTicks,advance,HistoryPublish.error,bind_ok]
      exact ih va vb same
    | busy =>
      obtain ⟨z,call,val⟩ := HistoryBusy.busy a.schedule.2.1
      have vz : HistoryBusy.Valid z := by
        unfold HistoryBusy.Valid
        rw [val]
        unfold HistoryBusy.retry
        omega
      let next := {a with schedule := (a.schedule.1,z,a.schedule.2.2)}
      have v : Valid next.schedule := ⟨vz,va.2⟩
      simp only [applyTicks,advance,call,HistoryPublish.commit,bind_ok]
      exact ih v vb same
    | success o =>
      obtain ⟨x,y,hx,hy,vx,vy,eq⟩ := coupled va vb same o
      obtain ⟨p,q,hp,hq,validP,validQ,final⟩ := ih vx vy eq
      refine ⟨p,q,?_,?_,validP,validQ,final⟩
      · simp only [applyTicks,advance,hx,HistoryPublish.commit,bind_ok,hp]
      · change applyTicks complete b (o :: successes rest) = _
        rw [applyTicks,hy,bind_ok,hq]

theorem replay (s : Runtime) (valid : Valid s.schedule) (events : List Event) :
    ∃ x y, applyTicks advance s events = ok x ∧
      applyTicks complete s (successes events) = ok y ∧
      Valid x.schedule ∧ Valid y.schedule ∧ Same x y :=
  mixed valid valid ⟨rfl,rfl,rfl,rfl⟩ events

end PersistCollectionsProofKernel.HistoryFeedback
