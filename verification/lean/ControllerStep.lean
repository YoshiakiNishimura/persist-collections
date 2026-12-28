import Generated.Funs

namespace PersistCollectionsProofKernel.ControllerStep
open Aeneas Aeneas.Std Result

abbrev State (P : Type) := P × Option P × Std.U64
variable {P : Type} [DecidableEq P]

def plan (s : State P) (best : P) (valid : Bool) :=
  controller.prepare s.1 best valid (decide (best ≠ s.1)) (decide (s.2.1 = some best))

def step (s : State P) (best : P) (valid success : Bool) : Result (State P) := do
  let proposed ← plan s best valid
  controller.finish s proposed success

def inc (x : Std.U64) := core.num.U64.saturating_add x 1#u64

def transition (s : State P) (best : P) (valid success : Bool) : State P :=
  if success then
    if valid ∧ best ≠ s.1 ∧ s.2.1 ≠ some best then (s.1,some best,s.2.2)
    else (best,none,if best = s.1 then s.2.2 else inc s.2.2)
  else s

theorem proposal (s : State P) (best : P) (valid : Bool) :
    plan s best valid = ok
      (if valid ∧ best ≠ s.1 ∧ s.2.1 ≠ some best then (s.1,some best,false)
       else (best,none,decide (best ≠ s.1))) := by
  cases valid <;> by_cases e : best = s.1 <;> by_cases h : s.2.1 = some best <;>
    simp [plan,controller.prepare,replica.hold,e,h]

theorem changed_target (s : State P) (best : P) (valid : Bool) :
    ∃ p, plan s best valid = ok p ∧ (p.2.2 = true ↔ p.1 ≠ s.1) := by
  rw [proposal]
  refine ⟨_,rfl,?_⟩
  split <;> simp

theorem exact_step (s : State P) (best : P) (valid success : Bool) :
    step s best valid success = ok (transition s best valid success) := by
  rcases s with ⟨a,p,n⟩
  cases success <;> by_cases e : best = a <;> by_cases h : p = some best <;>
    cases valid <;> simp [step,proposal,controller.finish,transition,e,h,inc,lift]

theorem failure (s : State P) (best : P) (valid : Bool) :
    step s best valid false = ok s := by rw [exact_step]; rfl

theorem held (s : State P) (best : P) (diff : best ≠ s.1) (fresh : s.2.1 ≠ some best) :
    step s best true true = ok (s.1,some best,s.2.2) := by
  simp [exact_step,transition,diff,fresh]

theorem adopt (s : State P) (best : P) (valid : Bool)
    (diff : best ≠ s.1) (ready : valid = false ∨ s.2.1 = some best) :
    step s best valid true = ok (best,none,inc s.2.2) := by
  rcases ready with e|e <;> simp [exact_step,transition,diff,e]

theorem retry (a best : P) (n : Std.U64) (diff : best ≠ a) :
    (do let old ← step (a,some best,n) best true false
        step old best true true) = ok (best,none,inc n) := by
  simp only [failure,bind_ok]
  exact adopt _ _ _ diff (.inr rfl)

theorem inc_val (x : Std.U64) :
    (inc x).val = min 18446744073709551615 (x.val+1) := by
  simp only [inc,core.num.U64.saturating_add,UScalar.saturating_add,UScalar.val,BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by scalar_tac)]
  rw [UScalar.max_UScalarTy_U64_eq,U64.max_eq]
  rfl

theorem monotone (s : State P) (best : P) (valid success : Bool) :
    let n := (transition s best valid success).2.2.val
    s.2.2.val ≤ n ∧ n ≤ s.2.2.val + 1 := by
  have lim : s.2.2.val < 18446744073709551616 := s.2.2.hBounds
  unfold transition
  split_ifs <;> simp only [inc_val] <;> omega

-- No completed observation means no call to the installer.
def window (s : State P) (sample : Option (P × Bool)) (success : Bool) : Result (State P) :=
  match sample with
  | none => ok s
  | some (best,valid) => step s best valid success

theorem stutter (s : State P) (sample : Option (P × Bool)) (success : Bool)
    (h : sample = none ∨ success = false) : window s sample success = ok s := by
  rcases h with h|h
  · rw [h]; rfl
  · cases sample <;> simp [window,h,failure]

end PersistCollectionsProofKernel.ControllerStep
