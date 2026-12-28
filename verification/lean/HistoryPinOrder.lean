import HistoryWindow

namespace PersistCollectionsProofKernel.HistoryPinOrder
open HistoryPins
open PersistCollections.BPlusTree.Cow.Sessions.MVCC
open PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection

variable {xs : List Probe} {pins ordered : List Nat} {o : Option K}

theorem scanHead (h : Scan xs pins o)
    (minimum : (o = none ↔ pins = []) ∧ ∀ b, o = some b → b.val ∈ pins)
    (perm : pins.Perm ordered) (sorted : ordered.Pairwise (· ≤ ·)) :
    o.map (fun x => x.val) = ordered.head? := by
  cases o with
  | none =>
    have empty := minimum.1.mp rfl
    subst pins
    simp at perm
    simp [perm]
  | some b =>
    have mem := perm.mem_iff.mp (minimum.2 b rfl)
    cases ordered with
    | nil => contradiction
    | cons x rest =>
      have lb := watermark_le (b.val + 1) x pins (perm.mem_iff.mpr (by simp))
      rw [← low h] at lb
      simp [oldest] at lb
      have ub : x ≤ b.val := by
        rcases List.mem_cons.mp mem with eq | inside
        · exact eq.ge
        · exact (List.pairwise_cons.mp sorted).1 _ inside
      simp [Nat.le_antisymm lb ub]

def accepts (now : Nat) (marked : Nat → Bool) (roots : List Nat) :=
  !(roots.any fun g => g != now && !marked g)

theorem sameMarks (perm : pins.Perm ordered) (now : Nat) (marked : Nat → Bool) :
    accepts now marked pins = accepts now marked ordered := by
  unfold accepts
  rw [perm.any_eq]

-- The same stop means the same walk, including failed or missing links.
-- The current generation can be pinned without a corresponding delta.
def tracePlan (walk : Nat → Option (Nat → Bool)) (now : Nat)
    (stop : Option Nat) (roots : List Nat) : Option (Nat → Bool) :=
  match stop with
  | none => some (fun _ => false)
  | some base => (walk base).filter (fun marks => accepts now marks roots)

theorem tracePerm (walk : Nat → Option (Nat → Bool)) (now : Nat) (stop : Option Nat)
    (perm : pins.Perm ordered) :
    tracePlan walk now stop pins = tracePlan walk now stop ordered := by
  cases stop with
  | none => rfl
  | some base =>
    have eq : (fun marks => accepts now marks pins) = (fun marks => accepts now marks ordered) :=
      funext (sameMarks perm now)
    simp only [tracePlan,eq]

theorem checkedPlan {now : K} (h : HistoryWindow.Checked now xs pins o)
    (perm : pins.Perm ordered) (sorted : ordered.Pairwise (· ≤ ·))
    (walk : Nat → Option (Nat → Bool)) :
    let stop := o.map (fun x => x.val)
    stop = ordered.head? ∧
    tracePlan walk now.val stop pins = tracePlan walk now.val ordered.head? ordered := by
  dsimp only
  rw [scanHead (HistoryWindow.scan h) (HistoryWindow.minimum h) perm sorted]
  exact ⟨rfl,tracePerm walk now.val _ perm⟩

-- Manual watermark can discard every live generation after updating o.
variable {now : K}

theorem noPins (h : HistoryWindow.Checked now xs pins o) :
    o.isNone = pins.isEmpty := by
  have eq := (HistoryWindow.minimum h).1
  cases o <;> cases pins <;> simp_all

def liveAt (o : Option K) (g : Option K) : Bool :=
  g.any fun k => o.any fun b => decide (b.val ≤ k.val)

def anyPin (pins : List Nat) (g : Option K) : Bool :=
  g.any fun k => pins.any fun b => decide (b ≤ k.val)

theorem liveAtSpec (h : HistoryWindow.Checked now xs pins o) (g : Option K) :
    liveAt o g = anyPin pins g := by
  cases g with
  | none => rfl
  | some k =>
    cases o with
    | none =>
      have empty := (HistoryWindow.minimum h).1.mp rfl
      subst pins
      rfl
    | some b =>
      have mem := (HistoryWindow.minimum h).2 b rfl
      apply Bool.eq_iff_iff.mpr
      simp only [liveAt,anyPin,Option.any_some,decide_eq_true_eq,List.any_eq_true]
      constructor
      · exact fun le => ⟨_,mem,le⟩
      · rintro ⟨a,inside,le⟩
        have lb := watermark_le (b.val + 1) a pins inside
        rw [← low (HistoryWindow.scan h)] at lb
        simp [oldest] at lb
        exact Nat.le_trans lb le

theorem streamingDecision (h : HistoryWindow.Checked now xs pins o)
    (g : Option K) (cut : K) :
    history_gc.removable g (liveAt o g) cut now o.isNone =
    history_gc.removable g (anyPin pins g) cut now pins.isEmpty := by
  rw [liveAtSpec h,noPins h]

theorem keepPinned (h : HistoryWindow.Checked now xs pins o)
    (base g cut : K) (busy : (base,false) ∈ xs) (covered : base.val ≤ g.val) :
    history_gc.removable (some g) (liveAt o (some g)) cut now o.isNone =
      Aeneas.Std.Result.ok false := by
  rw [streamingDecision h]
  have live : anyPin pins (some g) = true := by
    simp only [anyPin,Option.any_some,List.any_eq_true,decide_eq_true_eq]
    exact ⟨_,(membership (HistoryWindow.scan h) base).mpr busy,covered⟩
  rw [live]
  rfl

end PersistCollectionsProofKernel.HistoryPinOrder
