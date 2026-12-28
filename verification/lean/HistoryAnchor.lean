import HistoryRetry

namespace PersistCollectionsProofKernel.HistoryAnchor
open HistoryLinks (Node)

-- Decoded candidates of the correct schema, with readable manifests.
abbrev Slots := Nat → Option Node
def slot (x : Node) := x.generation.val % 2

def newest (a b : Option Node) : Option Node :=
  match a,b with
  | none,y => y
  | x,none => x
  | some x,some y => if x.generation.val < y.generation.val then some y else some x

def recover (s : Slots) := newest (s 0) (s 1)

def Current (s : Slots) (x : Node) : Prop :=
  s (slot x) = some x ∧
  ∀ i y, i ≠ slot x → s i = some y → y.generation.val < x.generation.val

theorem reads {s x} (ok : Current s x) : recover s = some x := by
  obtain ⟨atSlot,older⟩ := ok
  have choice : slot x = 0 ∨ slot x = 1 := by unfold slot; omega
  rcases choice with h | h
  · rw [h] at atSlot older
    rw [recover,atSlot]
    cases e : s 1 with
    | none => rfl
    | some y => simp [newest,Nat.not_lt.mpr (older 1 y (by decide) e).le]
  · rw [h] at atSlot older
    rw [recover,atSlot]
    cases e : s 0 with
    | none => rfl
    | some y => simp [newest,older 0 y (by decide) e]

inductive Outcome where
  | unchanged
  | rejected
  | installed

def publish (s : Slots) (y : Node) (result : Outcome) : Slots := fun i =>
  if i = slot y then
    match result with
    | .unchanged => s i
    | .rejected => none
    | .installed => some y
  else s i

def selected (x y : Node) : Outcome → Node
  | .installed => y
  | _ => x

theorem preserves {s x y} (ok : Current s x)
    (succ : y.generation.val = x.generation.val + 1) (out : Outcome) :
    Current (publish s y out) (selected x y out) := by
  have diff : slot x ≠ slot y := by unfold slot; omega
  cases out with
  | unchanged =>
    have same : publish s y .unchanged = s := by funext i; unfold publish; split <;> rfl
    rw [same]; exact ok
  | rejected =>
    refine ⟨by simp [selected,publish,diff,ok.1],?_⟩
    intro i z ne hz
    by_cases h : i = slot y
    · simp [publish,h] at hz
    · exact ok.2 i z ne (by simpa [publish,h] using hz)
  | installed =>
    refine ⟨by simp [publish,selected],?_⟩
    intro i z ne hz
    change i ≠ slot y at ne
    have old : s i = some z := by simpa [publish,ne] using hz
    change z.generation.val < y.generation.val
    by_cases h : i = slot x
    · rw [h,ok.1] at old
      cases old
      omega
    · have := ok.2 i z h old
      omega

theorem compaction {s x y z} (ok : Current s x)
    (first : y.generation.val = x.generation.val + 1)
    (second : z.generation.val = y.generation.val + 1) (out : Outcome) :
    recover (publish (publish s y .installed) z out) = some (selected y z out) ∧
    x.generation.val < (selected y z out).generation.val := by
  have mid : Current (publish s y .installed) y := preserves ok first .installed
  refine ⟨reads (preserves mid second out),?_⟩
  cases out <;> simp only [selected] <;> omega

inductive Transitions : Slots → Node → Slots → Node → Prop where
  | start (s x) : Transitions s x s x
  | step {s x t y z} (prior : Transitions s x t y)
      (succ : z.generation.val = y.generation.val + 1) (out : Outcome) :
      Transitions s x (publish t z out) (selected y z out)

theorem monotone {s x t y} (ok : Current s x) (steps : Transitions s x t y) :
    Current t y ∧ x.generation.val ≤ y.generation.val := by
  induction steps with
  | start => exact ⟨ok,Nat.le_refl _⟩
  | step prior succ out ih =>
    refine ⟨preserves ih.1 succ out,?_⟩
    have := ih.2
    cases out <;> simp only [selected] <;> omega

open HistoryPhysical (Disk Visit encoded)
open HistoryRetry (Run)
open HistoryPublication (Directory pick select)
open HistoryGenerations (recent)
open HistoryBuckets (Batch build)
open HistoryBlocks (journal)
open HistoryHolders (Probes Covered live)
open HistoryRequests (Track plan extend)
open HistoryIntervals (search)
open HistoryRows (Fits)
open HistoryStream (Blocks)
open HistoryCheckedStream (decoded rows)
open PersistCollections.BPlusTree.Cow.Sessions (Values run)
open PersistCollections.BPlusTree.Cow.Sessions.MVCC
open PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection

theorem conflict {floor retained} (bs : List Batch)
    (path : HistoryRounds.Timeline floor retained (journal (bs.map build)))
    {xs pins o a d now} (scan : HistoryPins.Scan xs pins o) (ps : Probes a xs d)
    (covered : Covered a xs) (eq : floor.val = HistoryPins.oldest o now)
    {disk final : Disk} {wire} (decode : disk.decode = HistoryWire.decode wire)
    {pin root : Node} (held : live d pin.generation) (s : Values) (t : Trace)
    {ranges points} (tr : Track t.reads ranges points)
    {c limit} (ds : List Directory)
    {slots old next} (ok : Current slots old) (events : Transitions slots old next root)
    (steps : Run wire c pin.generation disk s pin (recent pin.generation.val bs) ds final root)
    (fit : ∀ dir ∈ ds, ∀ b ∈ dir.blocks, Fits c limit (rows b)) :
    let ns := ((recent pin.generation.val bs).map Batch.base).reverse
    let gs := ds.map (select (pick (t := t) tr))
    recover next = some root ∧ old.generation.val ≤ root.generation.val ∧
    Visit final (pick (t := t) tr) pin.generation root pin ns (gs.reverse.map (encoded c)) ∧
    ∃ outputs, List.Forall₂ Blocks (gs.map decoded) outputs ∧
    (HistoryVisit.accepted (fun k => search (plan tr) (extend points t.edits) k k)
      pin.generation.val ns outputs ↔
      Valid s (run s ((recent pin.generation.val bs).flatMap Batch.edits)) t) := by
  obtain ⟨current,le⟩ := monotone ok events
  exact ⟨reads current,le,HistoryRetry.interleavedConflict bs path scan ps covered eq decode
    held s t tr ds steps fit⟩

end PersistCollectionsProofKernel.HistoryAnchor
