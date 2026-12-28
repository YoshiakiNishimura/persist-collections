import HistoryArray

namespace PersistCollectionsProofKernel.HistoryMode
open Aeneas Aeneas.Std Result
abbrev K := Std.U64
abbrev Scores := Std.Array K 3#usize
abbrev Mode := history_gc.Mode

def index : Mode → K
  | .Watermark => 0#u64
  | .ReferenceCounting => 1#u64
  | .MarkAndSweep => 2#u64

theorem slot_spec (m : Mode) : history_gc.slot m = ok (index m) := by
  cases m <;> rfl

theorem injective : Function.Injective index := by
  intro a b
  cases a <;> cases b <;> simp [index]

theorem safe (m : Mode) : (index m).val < 3 := by cases m <;> decide

def first (s : Scores) := s.val[0]'(by simp)
def second (s : Scores) := s.val[1]'(by simp)
def third (s : Scores) := s.val[2]'(by simp)

theorem first_eq (s : Scores) : Std.Array.index_usize s 0#usize = ok (first s) := by
  simp [Std.Array.index_usize,first]
theorem second_eq (s : Scores) : Std.Array.index_usize s 1#usize = ok (second s) := by
  simp [Std.Array.index_usize,second]
theorem third_eq (s : Scores) : Std.Array.index_usize s 2#usize = ok (third s) := by
  simp [Std.Array.index_usize,third]

def enabled (old : Mode) (gate : K) :=
  decide (gate = 2#u64 ∨ index old = 2#u64)

theorem forced (old : Mode) (s : Scores) :
    history_gc.select_mode old 1#u64 s = ok (.MarkAndSweep,enabled old 1#u64) := by
  simp [history_gc.select_mode,slot_spec,enabled]

theorem from_winner (old : Mode) (s : Scores) (gate : K) (other : gate ≠ 1#u64)
    (m : Mode) (h : history_gc.winner (index old) (first s) (second s) (third s) =
      ok (index m)) :
    history_gc.select_mode old gate s = ok (m,enabled old gate) := by
  simp only [history_gc.select_mode,slot_spec,bind_ok,other,↓reduceIte,
    first_eq,second_eq,third_eq,h]
  cases m <;> by_cases two : gate = 2#u64 <;> simp [index,two,enabled] <;> apply bind_ok

open Maintenance.Allocator.Mutation.Recursive.HistoryGc
open ControllerStep (State step)

theorem index_of_winner (a w r m : K) :
    ∃ mode, index mode = winner a w r m := by
  unfold winner
  split <;> split
  · exact ⟨.MarkAndSweep,rfl⟩
  · exact ⟨.ReferenceCounting,rfl⟩
  · exact ⟨.MarkAndSweep,rfl⟩
  · exact ⟨.Watermark,rfl⟩

theorem selection (old : Mode) (s : Scores) (gate : K) :
    ∃ m, history_gc.select_mode old gate s = ok (m,enabled old gate) ∧
      index m = if gate = 1#u64 then 2#u64
        else winner (index old) (first s) (second s) (third s) := by
  by_cases one : gate = 1#u64
  · subst gate
    exact ⟨.MarkAndSweep,forced old s,by rw [ite_eq_left rfl]; rfl⟩
  · obtain ⟨m,eq⟩ := index_of_winner (index old) (first s) (second s) (third s)
    refine ⟨m,from_winner old s gate one m ?_,by rw [ite_eq_right one,eq]⟩
    rw [winner_spec,eq]

theorem optimal (old : Mode) (s : Scores) :
    ∃ m, history_gc.select_mode old 2#u64 s = ok (m,true) ∧
      price (first s) (second s) (third s) (index m) =
        min (min (first s).val (second s).val) (third s).val := by
  obtain ⟨m,call,eq⟩ := selection old s 2#u64
  refine ⟨m,by simpa [enabled] using call,?_⟩
  rw [eq,ite_eq_right (by decide),optimum]

def aligned (old : Mode) (s : Scores) (x : Sample) :=
  first s = score x.water x.files (decide (index old = 0#u64)) ∧
  second s = score x.count x.files (decide (index old = 1#u64)) ∧
  third s = score x.trace x.files (decide (index old = 2#u64))

def typedTick (old : Mode) (pending : Option K) (switches : K)
    (x : Sample) (s : Scores) (success : Bool) : Result (State K × Option K) := do
  let gate ← history_gc.gate x.eligible x.gaps x.pins x.files
  let state := (index old,pending,switches)
  if gate = 0#u64 then ok (state,none) else
    let p ← history_gc.policy x.files x.bytes x.budget x.growth x.eligible
    let choice ← history_gc.select_mode old gate s
    let best ← history_gc.slot choice.1
    let updated ← step state best choice.2 success
    ok (updated,if success then some p else none)

theorem integrated (old : Mode) (pending : Option K) (switches : K)
    (x : Sample) (s : Scores) (h : aligned old s x) (success : Bool) :
    typedTick old pending switches x s success =
      controllerTick (index old,pending,switches) x success := by
  obtain ⟨w,r,t⟩ := h
  simp only [typedTick,controllerTick,gate_spec,bind_ok]
  generalize (if x.eligible > 0#u64 then 2#u64 else
    if x.gaps > 0#u64 ∧ x.pins > 0#u64 ∧ x.files > 0#u64 then 1#u64 else 0#u64) = gate
  split
  · rfl
  · obtain ⟨m,call,eq⟩ := selection old s gate
    simp only [policy_spec,call,bind_ok,slot_spec,eq,enabled,w,r,t]
    by_cases one : gate = 1#u64 <;>
      simp only [bind_ok,recommend,cost_spec,
        winner_spec,one,↓reduceIte]

theorem retained (old : Mode) (pending : Option K) (switches : K)
    (x : Sample) (s : Scores) (h : aligned old s x) :
    typedTick old pending switches x s false = ok ((index old,pending,switches),none) := by
  rw [integrated _ _ _ _ _ h,failed_tick]

theorem accepted (old : Mode) (pending : Option K) (switches : K)
    (x : Sample) (s : Scores) (h : aligned old s x) :
    ∃ out, typedTick old pending switches x s true = ok out ∧
      decision out = model x (index old) pending := by
  rw [integrated _ _ _ _ _ h]
  exact accepted_tick _ _

theorem recorded (old : Mode) (a : HistoryArray.Costs) (us files : K) :
    ∃ b, history_gc.observe_all a (some (index old)) us files = ok b ∧
      ∀ other : Mode, other ≠ old →
        HistoryArray.read b (index other) = HistoryArray.read a (index other) := by
  obtain ⟨b,call,values⟩ := HistoryArray.selected a (index old) us files (safe old) _
    (observe_spec _ true _ _)
  refine ⟨b,call,?_⟩
  intro other ne
  rw [values,ite_eq_right (fun h => ne (injective h.symm))]

end PersistCollectionsProofKernel.HistoryMode
