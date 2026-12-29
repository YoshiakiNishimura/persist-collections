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

end PersistCollectionsProofKernel.HistoryFirst
