import SessionFence

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.PointGet
open Aeneas Aeneas.Std Result

variable {K α : Type} [LinearOrder K]

def adjacent : List K → Bool
  | x::y::xs => decide (x < y) && adjacent (y::xs)
  | _ => true

theorem adjacentSpec (xs : List K) :
    adjacent xs = true ↔ xs.Pairwise (· < ·) := by
  rw [← List.isChain_iff_pairwise]
  induction xs with
  | nil => simp [adjacent]
  | cons x xs ih =>
    cases xs with
    | nil => simp [adjacent]
    | cons y ys => simp only [adjacent,Bool.and_eq_true,decide_eq_true_eq,List.isChain_cons_cons,ih]

def earlier (parent : Std.U64) : List Std.U64 → Result Bool
  | [] => ok true
  | a::xs => valid_child a parent >>= fun good => if good then earlier parent xs else ok false

theorem earlierSpec (parent : Std.U64) (xs : List Std.U64) :
    earlier parent xs = ok (xs.all fun a => decide (a.val < parent.val)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : a.val < parent.val <;> simp [earlier,valid_child,h,ih]

-- A leaf has no child addresses. Branch keys and addresses are projections
-- of the same list of links.
structure Shape (α K : Type) where
  keys : α → List K
  children : α → List Std.U64

variable {p b : Nat} {c : Payload α p b} {d : Snapshot α}

def structural (s : Shape α K) (parent : Std.U64) (page : α) : Result Bool :=
  if (s.keys page).length ≤ 16 && adjacent (s.keys page)
  then earlier parent (s.children page) else ok false

theorem structuralSpec (s : Shape α K) (parent : Std.U64) (page : α) :
    structural s parent page = ok true ↔
    (s.keys page).length ≤ 16 ∧ (s.keys page).Pairwise (· < ·) ∧
      ∀ a ∈ s.children page, a.val < parent.val := by
  unfold structural
  rw [earlierSpec]
  split <;> simp_all [adjacentSpec]

theorem structuralTotal (s : Shape α K) (parent : Std.U64) (page : α) :
    ∃ good, structural s parent page = ok good := by
  unfold structural
  split
  · exact ⟨_,earlierSpec _ _⟩
  · exact ⟨_,rfl⟩

def inspectPage (s : Shape α K) (parent : Std.U64) (d : Snapshot α)
    (c : Payload α p b) (r : Checked K) : Result (Option (α × Nat) × Payload α p b) :=
  let step := checked s.keys d c r
  match step.1 with
  | none => ok (none,c)
  | some v => structural s parent v.1 >>= fun good =>
      if good then ok (some v,step.2) else ok (none,c)

theorem inspectSpec (s : Shape α K) (parent : Std.U64) (h : c.Sound d)
    (r : Checked K) (address : r.request.address = parent.val) (v : α × Nat) :
    (∃ next, inspectPage s parent d c r = ok (some v,next)) ↔
      d.read parent.val r.request.count = some v ∧
      (∃ tail, s.keys v.1 = r.first :: tail) ∧
      (s.keys v.1).length ≤ 16 ∧ (s.keys v.1).Pairwise (· < ·) ∧
      ∀ a ∈ s.children v.1, a.val < parent.val := by
  rw [← structuralSpec, ← address, ← and_assoc, ← acceptedIff s.keys h r v]
  unfold inspectPage
  dsimp only
  cases e : (checked s.keys d c r).1 with
  | none => simp
  | some w =>
    obtain ⟨good,eq⟩ := structuralTotal s parent w.1
    cases good <;> by_cases he : w = v <;> simp_all

theorem inspectState (s : Shape α K) (parent : Std.U64) (h : c.Sound d)
    (r : Checked K) :
    ∃ value next, inspectPage s parent d c r = ok (value,next) ∧
      next.Sound d ∧ (value = none → next = c) := by
  unfold inspectPage
  dsimp only
  cases (checked s.keys d c r).1 with
  | none => exact ⟨none,c,rfl,h,fun _ => rfl⟩
  | some w =>
    obtain ⟨good,eq⟩ := structuralTotal s parent w.1
    cases good with
    | false => exact ⟨none,c,by simp [eq],h,fun _ => rfl⟩
    | true => exact ⟨some w,_,by simp [eq],(checkedSpec s.keys h r).2.1,by simp⟩

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.PointGet
