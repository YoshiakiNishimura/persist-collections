import HistoryAnchorBytes

namespace PersistCollectionsProofKernel.HistoryOpen
open HistoryAnchorBytes (Anchor read slots node)
open HistoryAnchor (Slots Current Transitions)
open HistoryFooter (Bytes)
open HistorySweep (K)

def update (best candidate : Option Anchor) : Option Anchor :=
  match candidate with
  | none => best
  | some a =>
    if best.all (fun old => decide (old.node.generation.val < a.node.generation.val))
    then some a else best

def choose (a b : Option Anchor) := [a,b].foldl update none

theorem selection (a b : Option Anchor) :
    (choose a b).map Anchor.node =
      HistoryAnchor.newest (a.map Anchor.node) (b.map Anchor.node) := by
  cases a <;> cases b <;> simp [choose,update,HistoryAnchor.newest]
  split <;> rfl

inductive Error (ε : Type) where
  | invalid
  | load (cause : ε)

variable {α ε : Type}

def valid (schema : K) (a : Option Anchor) := a.all fun x => decide (x.schema = schema)

def openImage (schema : K) (image : Bytes) (load : Anchor → Except ε α) :
    Except (Error ε) (Option α) :=
  let a := read (image.take 64)
  let b := read ((image.drop 64).take 64)
  if image.length = 128 ∧ valid schema a ∧ valid schema b then
    match choose a b with
    | none => if image.all (· == 0) then .ok none else .error .invalid
    | some root =>
      match load root with
      | .error e => .error (.load e)
      | .ok state => .ok (some state)
  else .error .invalid

theorem scan (image : Bytes) :
    (choose (read (image.take 64)) (read ((image.drop 64).take 64))).map Anchor.node =
      HistoryAnchor.recover (slots image) := by
  rw [selection]
  rfl

theorem noRollback {s x y image} (ok : Current s x) (steps : Transitions s x (slots image) y)
    (schema : K) (load : Anchor → Except ε α)
    (size : image.length = 128) (a : valid schema (read (image.take 64)))
    (b : valid schema (read ((image.drop 64).take 64))) :
    ∃ root, root.node = y ∧ x.generation.val ≤ root.node.generation.val ∧
      openImage schema image load =
        match load root with
        | .error e => .error (.load e)
        | .ok state => .ok (some state) := by
  obtain ⟨current,le⟩ := HistoryAnchor.monotone ok steps
  obtain ⟨root,chosen,eq⟩ := Option.map_eq_some_iff.mp ((scan image).trans (HistoryAnchor.reads current))
  refine ⟨root,eq,eq.symm ▸ le,?_⟩
  simp only [openImage,size,a,b,and_self,ite_true,chosen]

end PersistCollectionsProofKernel.HistoryOpen
