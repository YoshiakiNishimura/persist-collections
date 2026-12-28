import DurableGeneration

namespace PersistCollectionsProofKernel.HistoryCache
open Aeneas Aeneas.Std Result

variable {α : Type}

-- The logical stamp is a ghost field recording where the cached value came from.
structure Cache (α : Type) where
  physical : Std.U64
  logical : Std.U64
  value : α

def Aligned (s : Cache α) := s.physical = s.logical

inductive Event (α : Type) where
  | failed (observed : Std.U64)
  | refresh (stamp : Std.U64) (value : α)
  | compact (stamp : Std.U64)
  | publish (stamp : Std.U64) (value : α)

def step (s : Cache α) : Event α → Cache α
  | .failed _ => s
  | .refresh g v | .publish g v => ⟨g,g,v⟩
  | .compact g => ⟨g,g,s.value⟩

theorem aligned {s : Cache α} (ok : Aligned s) (events : List (Event α)) :
    Aligned (events.foldl step s) := by
  induction events generalizing s with
  | nil => exact ok
  | cons e es ih =>
    apply ih
    cases e <;> simp [step,Aligned] at *; assumption

theorem failures (s : Cache α) (observed : List Std.U64) :
    (observed.map Event.failed).foldl step s = s := by
  induction observed with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem authorized {s : Cache α} (ok : Aligned s) (events : List (Event α))
    (root next : Std.U64) :
    let cached := events.foldl step s
    committed_generation root cached.physical = Result.ok (.Ok next) ↔
      cached.logical.val = root.val ∧ next.val = root.val + 1 := by
  intro cached
  rw [durable_success,show cached.physical = cached.logical from aligned ok events]

theorem stale {s : Cache α} (same : Aligned s) (observed : List Std.U64)
    (root next : Std.U64) (lt : s.logical.val < root.val) :
    committed_generation root ((observed.map Event.failed).foldl step s).physical ≠
      ok (.Ok next) := by
  unfold Aligned at same
  rw [failures,ne_eq,durable_success]
  exact fun h => (Nat.ne_of_lt lt) (same ▸ h.1)

end PersistCollectionsProofKernel.HistoryCache
