import HistoryController

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.HistoryGc
open Aeneas Aeneas.Std Result
open ReplicaCost (K cap plus addSpec)
open Planner (limit bound)
open PersistCollectionsProofKernel.ControllerStep (State)

abbrev FileObservation := Option K × K
abbrev Totals := K × K × K × K

structure Window where
  oldest : K
  current : K
  pins : K

def eligibleFile (w : Window) (e : FileObservation) : Bool :=
  match e.1 with
  | none => true
  | some g => decide (w.pins.val = 0 ∨ g.val < w.oldest.val)

def coveredFile (w : Window) (e : FileObservation) : Bool :=
  match e.1 with
  | none => false
  | some g => decide (w.pins.val ≠ 0 ∧ w.oldest.val ≤ g.val ∧ g.val < w.current.val)

def totalsOf (w : Window) (xs : List FileObservation) : Totals :=
  (cap xs.length,cap (xs.map fun e => e.2.val).sum,
    cap (xs.filter (eligibleFile w)).length,cap (xs.filter (coveredFile w)).length)

-- Reverse chronological observations, so extending the scan does not
-- require any permutation assumption on filesystem enumeration.
def accumulate (w : Window) : List FileObservation → Result Totals
  | [] => ok (0#u64,0#u64,0#u64,0#u64)
  | (g,size)::xs => do
    let t ← accumulate w xs
    history_gc.sample_file t g size w.oldest w.current (decide (w.pins.val = 0))

theorem cap_add_file (n : Nat) (x : K) :
    core.num.U64.saturating_add (cap n) x = cap (x.val + n) := by
  rw [addSpec]
  apply UScalar.eq_of_val_eq
  simp only [plus,cap,UScalar.ofNatCore_val_eq]
  omega

theorem accumulated (w : Window) (xs : List FileObservation) :
    accumulate w xs = ok (totalsOf w xs) := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨gen,size⟩ := e
    rw [accumulate,ih,bind_ok]
    cases gen with
    | none =>
      simp [history_gc.sample_file,totalsOf,eligibleFile,coveredFile,lift,cap_add_file,Nat.add_comm,List.filter_cons]
    | some g =>
      have ge : g ≥ w.oldest ↔ w.oldest.val ≤ g.val := Iff.rfl
      have lt : g < w.current ↔ g.val < w.current.val := Iff.rfl
      by_cases empty : w.pins.val = 0 <;>
        by_cases low : g.val < w.oldest.val <;>
        by_cases high : g.val < w.current.val <;>
        simp [history_gc.sample_file,totalsOf,eligibleFile,coveredFile,lift,
          cap_add_file,Nat.add_comm,ge,lt,empty,low,high,← Nat.not_lt]

theorem partition_bound (w : Window) (xs : List FileObservation) :
    (xs.filter (eligibleFile w)).length + (xs.filter (coveredFile w)).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons e xs ih =>
    have disjoint : eligibleFile w e = true → coveredFile w e = false := by
      rcases e with ⟨_|g,size⟩
      · simp [coveredFile]
      · simp [eligibleFile,coveredFile]; omega
    cases a : eligibleFile w e with
    | true => simp [a,disjoint a]; omega
    | false =>
      cases b : coveredFile w e <;> simp [a,b] <;> omega

def sampleOf (w : Window) (xs : List FileObservation) : Sample :=
  let t := totalsOf w xs
  ⟨t.1,t.2.2.1,cap (w.current.val - w.oldest.val - (xs.filter (coveredFile w)).length),
    w.pins,t.2.1,0#u64,0#u64,0#u64,0#u64,0#u64⟩

def readSample (w : Window) (xs : List FileObservation) : Result Sample := do
  let t ← accumulate w xs
  let gaps ← history_gc.sample_gaps w.current w.oldest t.2.2.2
  ok ⟨t.1,t.2.2.1,gaps,w.pins,t.2.1,0#u64,0#u64,0#u64,0#u64,0#u64⟩

theorem gaps_spec (now oldest : K) (n : Nat) :
    history_gc.sample_gaps now oldest (cap n) = ok (cap (now.val - oldest.val - n)) := by
  simp only [history_gc.sample_gaps,difference_spec,bind_ok]
  have h := bound now
  have eq : (cap (now.val - oldest.val)).val - (cap n).val = now.val - oldest.val - n := by
    simp only [cap,UScalar.ofNatCore_val_eq]
    omega
  rw [eq]

theorem read_spec (w : Window) (xs : List FileObservation) :
    readSample w xs = ok (sampleOf w xs) := by
  simp only [readSample,accumulated,sampleOf,totalsOf,bind_ok,gaps_spec]

theorem sample_bounds (w : Window) (xs : List FileObservation) :
    (sampleOf w xs).eligible.val ≤ (sampleOf w xs).files.val ∧
    (sampleOf w xs).gaps.val ≤ w.current.val - w.oldest.val ∧
    (sampleOf w xs).bytes.val ≤ limit := by
  have h := List.length_filter_le (eligibleFile w) xs
  simp only [sampleOf,totalsOf,cap,UScalar.ofNatCore_val_eq]
  omega

def directoryTick (w : Window) (xs : List FileObservation) (s : State K)
    (x : Measurement) (budget : K) (success : Bool) : Result (State K × Option K) := do
  let next ← readSample w xs
  measuredTick s x next budget success

theorem directory_spec (w : Window) (xs : List FileObservation) (s : State K)
    (x : Measurement) (budget : K) (success : Bool) :
    directoryTick w xs s x budget success =
      controllerTick s (nextInput x (sampleOf w xs) budget) success := by
  rw [directoryTick,read_spec]
  rw [bind_ok,measured_spec]

-- Both metadata adapters see the same locked regular files. Sampling
-- deltas and stages separately preserves the input to the controller.
theorem relativeSample {α : Type} (w : Window) (ds ts : List (Option K × α))
    (relative full : α → K)
    (same : ∀ e ∈ ds ++ ts, relative e.2 = full e.2)
    (s : State K) (x : Measurement) (budget : K) (success : Bool) :
    directoryTick w (ds.map (fun e => (e.1, relative e.2)) ++
      ts.map (fun e => (e.1, relative e.2))) s x budget success =
    controllerTick s (nextInput x
      (sampleOf w ((ds ++ ts).map (fun e => (e.1, full e.2)))) budget) success := by
  have eq : (ds ++ ts).map (fun e => (e.1, relative e.2)) =
      (ds ++ ts).map (fun e => (e.1, full e.2)) := by
    apply List.map_congr_left
    intro e he
    simp [same e he]
  rw [← List.map_append, eq, directory_spec]

theorem directory_failure (w : Window) (xs : List FileObservation) (s : State K)
    (x : Measurement) (budget : K) :
    directoryTick w xs s x budget false = ok (s,none) := by
  rw [directory_spec,failed_tick]

theorem directory_choice (w : Window) (xs : List FileObservation) (s : State K)
    (x : Measurement) (budget : K) :
    ∃ out, directoryTick w xs s x budget true = ok out ∧
      decision out = model (nextInput x (sampleOf w xs) budget) s.1 s.2.1 := by
  rw [directory_spec]
  exact accepted_tick _ _

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.HistoryGc
