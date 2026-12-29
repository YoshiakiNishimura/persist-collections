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

end PersistCollectionsProofKernel.HistoryFirst
