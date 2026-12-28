import HistoryPins
import HistorySample

namespace PersistCollectionsProofKernel.HistoryWindow
open Aeneas Aeneas.Std Result HistoryPins
open PersistCollections.BPlusTree.Cow.Sessions.MVCC
open PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection

/-- Completed lock observations that passed the Rust guard before any unlink. -/
inductive Checked (now : K) : List Probe → List Nat → Option K → Prop where
  | empty : Checked now [] [] none
  | step {xs pins o} (prior : Checked now xs pins o) (g : K) (exclusive active : Bool)
      (z : Option K) (probe : history_gc.pin_probe (E := Unit) o g (.Ok exclusive) =
        ok (.Ok (active,z))) (guard : history_gc.valid_pin active g now = ok true) :
      Checked now ((g,exclusive)::xs) (if active then pins ++ [g.val] else pins) z

variable {now : K} {xs : List Probe} {pins : List Nat} {o : Option K}

theorem valid (active : Bool) (g now : K) :
    history_gc.valid_pin active g now = ok true ↔ (active → g.val ≤ now.val) := by
  cases active <;> simp [history_gc.valid_pin]

theorem scan (h : Checked now xs pins o) : Scan xs pins o := by
  induction h with
  | empty => exact .empty
  | step _ g free active z probe _ ih => exact .step ih g free active z probe

theorem bounded (h : Checked now xs pins o) : ∀ b ∈ pins, b ≤ now.val := by
  induction h with
  | empty => simp
  | step _ g free active z probe guard ih =>
    cases active with
    | false => exact ih
    | true =>
      have le := (valid true g now).mp guard rfl
      simp only [↓reduceIte,List.mem_append,List.mem_singleton]
      rintro b (mem|rfl)
      · exact ih b mem
      · exact le

theorem no_future (h : Checked now xs pins o) (g : K) (busyPin : (g,false) ∈ xs) :
    g.val ≤ now.val := bounded h _ ((membership (scan h) g).mpr busyPin)

theorem minimum (h : Checked now xs pins o) :
    (o = none ↔ pins = []) ∧ ∀ b, o = some b → b.val ∈ pins := by
  induction h with
  | empty => simp
  | @step xs pins o prior g free active z probe guard ih =>
    cases free with
    | true =>
      rw [unlocked] at probe
      simp at probe
      obtain ⟨rfl,rfl⟩ := probe
      exact ih
    | false =>
      cases o with
      | none =>
        simp [history_gc.pin_probe] at probe
        obtain ⟨rfl,rfl⟩ := probe
        simp
      | some b =>
        have mem := ih.2 b rfl
        simp [history_gc.pin_probe] at probe
        split at probe <;> simp at probe <;> obtain ⟨rfl,rfl⟩ := probe <;> simp [mem]

theorem window_start (h : Checked now xs pins o) :
    (o.getD now).val = watermark now.val pins := by
  rw [← low (scan h)]
  cases o with
  | none => rfl
  | some b =>
    have le := bounded h _ ((minimum h).2 b rfl)
    exact (min_eq_left le).symm

theorem cardinality (h : Checked now xs pins o) :
    pins.length = (xs.filter fun x => !x.2).length := by
  induction h with
  | empty => rfl
  | step _ g free active z probe guard ih =>
    have eq := (probe_spec _ _ _ _ _ probe).1
    cases free <;> simp [eq,ih]

theorem empty_iff (h : Checked now xs pins o) (n : K) (size : n.val = pins.length) :
    n.val = 0 ↔ o = none := by rw [size,List.length_eq_zero_iff,(minimum h).1]

theorem valid_window (h : Checked now xs pins o) : (o.getD now).val ≤ now.val := by
  cases o with
  | none => exact le_refl _
  | some b => exact bounded h _ ((minimum h).2 b rfl)

-- The interval exists only in the specification. Runtime uses subtraction.
def span (lo hi : Nat) := List.range' lo (hi-lo)
def inside (lo hi g : Nat) := decide (lo ≤ g ∧ g < hi)
def missing (lo hi : Nat) (ids : List Nat) :=
  (span lo hi).filter fun g => !(ids.contains g)

theorem span_mem (lo hi g : Nat) : g ∈ span lo hi ↔ lo ≤ g ∧ g < hi := by
  simp only [span,List.mem_range',one_mul]
  constructor
  · rintro ⟨i,lt,rfl⟩; omega
  · intro h; exact ⟨g-lo,by omega,by omega⟩

theorem exact_missing (lo hi : Nat) {ids : List Nat} (unique : ids.Nodup) :
    hi - lo - (ids.filter (inside lo hi)).length = (missing lo hi ids).length := by
  have perm : (ids.filter (inside lo hi)).Perm ((span lo hi).filter ids.contains) := by
    apply (List.perm_ext_iff_of_nodup (unique.filter _) ((List.nodup_range' 1).filter _)).mpr
    intro g
    simp [inside,and_comm]; omega
  have part (ys : List Nat) : (ys.filter ids.contains).length +
      (ys.filter fun g => !(ids.contains g)).length = ys.length := by
    induction ys with
    | nil => rfl
    | cons g ys ih =>
      cases h : ids.contains g <;> simp only [List.filter_cons,h,Bool.not_true,Bool.not_false,
        Bool.false_eq_true,↓reduceIte,List.length_cons] <;> omega
  rw [perm.length_eq]
  have eq := part (span lo hi)
  have len : (span lo hi).length = hi-lo := List.length_range'
  unfold missing
  omega

open Maintenance.Allocator.Mutation.Recursive.HistoryGc
open Maintenance.Allocator.Mutation.Recursive.Planner (limit bound)
open Maintenance.Allocator.Mutation.Recursive.ReplicaCost (cap)
open ControllerStep (State)

def idsOf (files : List FileObservation) :=
  files.filterMap fun e => e.1.map UScalar.val

def observedWindow (now : K) (o : Option K) (n : K) : Window :=
  ⟨o.getD now,now,n⟩

theorem covered (h : Checked now xs pins o) (n : K) (size : n.val = pins.length)
    (files : List FileObservation) :
    (files.filter (coveredFile (observedWindow now o n))).length =
      ((idsOf files).filter (inside (watermark now.val pins) now.val)).length := by
  rw [← window_start h]
  induction files with
  | nil => rfl
  | cons e files ih =>
    rcases e with ⟨_|g,bytes⟩
    · simpa [idsOf,coveredFile] using ih
    · unfold idsOf at *
      by_cases zero : n.val = 0
      · have atNow := (empty_iff h n size).mp zero
        simp [coveredFile,observedWindow,zero,inside,atNow] at *
        exact ih
      · simp [coveredFile,observedWindow,zero,inside,List.filter_cons]
        split <;> simpa [observedWindow] using ih

theorem gaps_exact (h : Checked now xs pins o) (n : K) (size : n.val = pins.length)
    (files : List FileObservation) (unique : (idsOf files).Nodup) :
    (sampleOf (observedWindow now o n) files).gaps.val =
      (missing (watermark now.val pins) now.val (idsOf files)).length := by
  simp only [sampleOf,cap,UScalar.ofNatCore_val_eq]
  rw [covered h n size]
  simp only [observedWindow]
  rw [window_start h,min_eq_right (by have := bound now; omega),exact_missing _ _ unique]

theorem choice (h : Checked now xs pins o) (n : K) (size : n.val = pins.length)
    (files : List FileObservation) (s : State K) (x : Measurement) (budget : K) :
    ∃ out, directoryTick (observedWindow now o n) files s x budget true = ok out ∧
      decision out = model (nextInput x
        (sampleOf ⟨cap (watermark now.val pins), now,
          cap (xs.filter fun probe => !probe.2).length⟩ files) budget) s.1 s.2.1 := by
  rw [← window_start h,← cardinality h,← size,cap_eq,cap_eq]
  exact directory_choice _ _ _ _ _

end PersistCollectionsProofKernel.HistoryWindow
