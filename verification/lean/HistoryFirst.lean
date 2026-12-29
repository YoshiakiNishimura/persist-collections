import HistoryPinOrder
import HistoryDecision

namespace PersistCollectionsProofKernel.HistoryFirst
open Aeneas Aeneas.Std Result HistoryCounts HistoryDecision
open HistorySweep (K allowed)
open PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection

def positive (xs : List Nat) (g : Nat) := xs.head?.any (fun p => decide (p ≤ g))

theorem first (xs : List Nat) (sorted : xs.Pairwise (· ≤ ·)) (g : Nat) :
    positive xs g = decide (0 < references xs g) := by
  cases xs with
  | nil => simp [positive,references]
  | cons x xs =>
    have h := cutAt (x::xs) g sorted 0 (by simp)
    change x ≤ g ↔ _ at h
    simp [positive,h]

def fast (p : Slice K) (s : Settings) (g : Option K) :=
  history_gc.removable g (g.any (fun k => positive (roots p) k.val))
    s.cut s.current p.val.isEmpty

-- Unlike a count lookup, the first-element test needs no virtual slot.
theorem correct (p : Slice K) (s : Settings) (g : Option K)
    (sorted : (roots p).Pairwise (· ≤ ·)) :
    fast p s g = allowed (context p s) g := by
  cases g with
  | none => rfl
  | some k =>
    simp [fast,allowed,context,first _ sorted,protect]

theorem equivalent (p : Slice K) (s : Settings) (g : Option K)
    (sorted : (roots p).Pairwise (· ≤ ·))
    (room : p.val.length + 1 < 2 ^ UScalarTy.Usize.numBits) :
    fast p s g = history_gc.pin_removable g p s.cut s.current :=
  (correct p s g sorted).trans (decision sorted room g).symm

theorem checkedHead {xs pins o} (p : Slice K) (s : Settings)
    (checked : HistoryWindow.Checked s.current xs pins o)
    (perm : pins.Perm (roots p)) (sorted : (roots p).Pairwise (· ≤ ·)) :
    p.val.head? = o ∧ ∀ g, fast p s g = allowed (context p s) g := by
  have agree := HistoryPinOrder.scanHead (HistoryWindow.scan checked)
    (HistoryWindow.minimum checked) perm sorted
  rw [roots,List.head?_map] at agree
  refine ⟨?_,fun g => correct p s g sorted⟩
  cases h : p.val.head? <;> cases o <;> simp [h] at agree ⊢
  exact UScalar.eq_of_val_eq agree.symm

def includePin (m : Option Nat) (x : Nat) := some (min (m.getD x) x)
def threshold (xs : List Nat) := xs.foldl includePin none

theorem positiveCount (xs : List Nat) (g : Nat) :
    (threshold xs).any (fun p => decide (p ≤ g)) = decide (0 < references xs g) := by
  induction xs using List.reverseRecOn with
  | nil => simp [threshold,references]
  | append_singleton xs x ih =>
    have eq : threshold (xs ++ [x]) = includePin (threshold xs) x := by
      simp [threshold]
    rw [eq]
    apply Bool.eq_iff_iff.mpr
    have prior := (Bool.eq_iff_iff.mp ih)
    simp only [references,List.length_pos_iff_exists_mem] at prior ⊢
    cases h : threshold xs <;> simp [h,includePin,List.filter_append] at prior ⊢ <;> grind

theorem agrees {xs pins o} (scan : HistoryPins.Scan xs pins o) :
    threshold pins = o.map UScalar.val := by
  induction scan with
  | empty => rfl
  | @step xs pins low prior g free active z probe ih =>
    cases free with
    | true =>
      rw [HistoryPins.unlocked] at probe
      simp at probe
      obtain ⟨rfl,rfl⟩ := probe
      exact ih
    | false =>
      have flag := (HistoryPins.probe_spec _ _ _ _ _ probe).1
      simp at flag
      subst active
      simp only [↓reduceIte,threshold,List.foldl_append,List.foldl_cons,List.foldl_nil]
      unfold threshold at ih
      rw [ih]
      cases low with
      | none =>
        simp [history_gc.pin_probe] at probe
        subst z
        simp [includePin]
      | some k =>
        have lt : k < g ↔ k.val < g.val := Iff.rfl
        simp [history_gc.pin_probe,lt] at probe
        split at probe <;> simp at probe <;> subst z <;> simp [includePin] <;> omega

def unsorted (pins : List Nat) (s : Settings) (g : Option K) :=
  history_gc.removable g (g.any fun k => (threshold pins).any fun p => decide (p ≤ k.val))
    s.cut s.current pins.isEmpty

theorem direct (pins : List Nat) (s : Settings) (g : Option K) :
    unsorted pins s g = allowed
      ⟨s.budget,s.auto,s.cut,s.current,protect .references s.current.val pins [],pins.isEmpty⟩ g := by
  cases g with
  | none => rfl
  | some k => simp [unsorted,allowed,positiveCount,protect]

-- The manual adapter retains only a running minimum. Probe observations
-- and the list of active generations are in opposite orders.
def online (xs : List HistoryPins.Probe) : Option Nat :=
  xs.foldr (fun p m => if p.2 then m else includePin m p.1.val) none

theorem stream {xs pins o} (scan : HistoryPins.Scan xs pins o) :
    online xs = threshold pins := by
  induction scan with
  | empty => rfl
  | step prior g free active z probe ih =>
    have flag := (HistoryPins.probe_spec _ _ _ _ _ probe).1
    cases free <;> simp [online,threshold,flag,List.foldl_append] at ih ⊢ <;> rw [ih]

theorem compact (pins : List Nat) :
    threshold (threshold pins).toList = threshold pins ∧
    (threshold pins).toList.isEmpty = pins.isEmpty := by
  have missing : threshold pins = none ↔ pins = [] := by
    induction pins using List.reverseRecOn with
    | nil => simp [threshold]
    | append_singleton xs x ih => simp [threshold,List.foldl_append,includePin]
  cases h : threshold pins with
  | none => simp [missing.mp h,threshold]
  | some g =>
    have ne : pins ≠ [] := fun e => by rw [e] at h; contradiction
    simp [threshold,includePin,ne]

theorem manual {xs pins o} (scan : HistoryPins.Scan xs pins o)
    (s : Settings) (g : Option K) :
    online xs = o.map UScalar.val ∧
    (online xs).toList.length ≤ 1 ∧
    unsorted (online xs).toList s g =
      allowed ⟨s.budget,s.auto,s.cut,s.current,protect .references s.current.val pins [],
        pins.isEmpty⟩ g := by
  rw [stream scan,← direct pins s g]
  refine ⟨agrees scan,?_,?_⟩
  · cases threshold pins <;> simp
  · simp only [unsorted,(compact pins).1,(compact pins).2]

open HistorySweep
open PersistCollections.BPlusTree.Cow.Sessions (Values)
open PersistCollections.BPlusTree.Cow.Sessions.MVCC

def summarized (xs : List HistoryPins.Probe) (s : Settings) : Context :=
  ⟨s.budget,s.auto,s.cut,s.current,
   fun g => (threshold (online xs).toList).any fun p => decide (p ≤ g),
   (online xs).toList.isEmpty⟩

theorem manualPrefix {xs pins o} (scan : HistoryPins.Scan xs pins o)
    {b : K} (busy : (b,false) ∈ xs) {cfg : Settings} {c final : Counts} {events}
    (run : Prefix (summarized xs cfg) c events final)
    (log : List Segment) (s : Values) (t : Trace) (q : Query t) :
    HistoryValid s (((needed b.val (remaining events log)).filter (intersects q)).map Segment.rows) t ↔
      Valid s (current s ((needed b.val log).map Segment.rows)) t := by
  have safe : needed b.val (remaining events log) = needed b.val log := by
    induction log with
    | nil => rfl
    | cons x xs' ih =>
      unfold remaining needed at *
      by_cases h : b.val ≤ x.base
      · have mem := (HistoryPins.membership scan b).mpr busy
        have pos : 0 < references pins x.base :=
          List.length_pos_of_mem (List.mem_filter.mpr ⟨mem,decide_eq_true h⟩)
        have keep := preserved run x.base (by
          simp only [summarized,stream scan,(compact pins).1,positiveCount,decide_eq_true pos])
        simp [keep,h,ih]
      · cases e : deleted events x.base <;> simp [h,e,ih]
  rw [safe]
  exact adaptive_iff_scan (.start log : Adaptive b.val log log) s t q

end PersistCollectionsProofKernel.HistoryFirst
