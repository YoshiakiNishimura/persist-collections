import SearchStrategy

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Optimizer
open PersistCollections SearchStrategy

inductive Path where
  | fullScan
  | orderedRange
  deriving DecidableEq

/-- None covers both an unavailable range path and a failed estimate. -/
def choose (scan : Nat) (rangeCost : Option Nat) : Path :=
  match rangeCost with
  | some work => if work < scan then .orderedRange else .fullScan
  | none => .fullScan

theorem chooses_range_iff (scan : Nat) (cost : Option Nat) :
    choose scan cost = .orderedRange ↔ ∃ w, cost = some w ∧ w < scan := by
  cases cost <;> simp [choose]

variable {rows : List Row} (p : Predicate) (bounded : ∀ r ∈ rows, r.id ≤ maxId)

def run (path : Path) := match path with
  | .fullScan => execute (fullScan rows p)
  | .orderedRange => execute (orderedRange rows p bounded)

theorem path_correct (path : Path) : run p bounded path = restrict rows p := by
  cases path <;> exact correct _

/-- Even adversarial estimates cannot change order, contents or multiplicity. -/
theorem auto_correct (scan : Nat) (cost : Option Nat) :
    run p bounded (choose scan cost) = restrict rows p :=
  path_correct p bounded _

theorem estimates_irrelevant (a b : Nat) (x y : Option Nat) :
    run p bounded (choose a x) = run p bounded (choose b y) :=
  (auto_correct p bounded a x).trans (auto_correct p bounded b y).symm

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Optimizer
