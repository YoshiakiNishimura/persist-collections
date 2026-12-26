import Optimizer

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Statistics
open PersistCollections Optimizer

structure Estimate where
  candidates : Nat
  hits : Nat

/-- The snapshot need not describe the current rows, even approximately. -/
abbrev Summary := Predicate → Nat → Option Estimate

def normalize (upper : Nat) (full : Bool) (raw : Option Estimate) : Nat × Option Nat :=
  match raw with
  | none => (upper, none)
  | some e =>
    let k := if full then upper else min upper e.candidates
    (k, some (min k e.hits))

theorem bounded_estimate (upper : Nat) (full : Bool) (raw : Option Estimate) :
    (normalize upper full raw).1 ≤ upper := by
  cases raw <;> cases full <;> simp [normalize]

variable {rows : List Row} (p : Predicate) (bounded : ∀ r ∈ rows, r.id ≤ maxId)
    (upper : Nat) (full : Bool) (rangeWork : Nat → Option Nat)

/-- Only estimated range cardinality reaches the cost function.
    Execution always uses the original predicate and current version. -/
def query (stats : Summary) :=
  let k := (normalize upper full (stats p rows.length)).1
  run p bounded (choose rows.length (rangeWork k))

theorem query_correct (stats : Summary) :
    query p bounded upper full rangeWork stats = restrict rows p :=
  auto_correct p bounded _ _

theorem stale_safe (old fresh : Summary) :
    query p bounded upper full rangeWork old =
    query p bounded upper full rangeWork fresh :=
  (query_correct p bounded upper full rangeWork old).trans
    (query_correct p bounded upper full rangeWork fresh).symm

theorem zero_still_reads (stats : Summary) (r : Row)
    (mem : r ∈ rows) (hit : p.eval r = true) :
    r ∈ query p bounded upper full rangeWork stats := by
  rw [query_correct]
  exact List.mem_filter.mpr ⟨mem, hit⟩

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Statistics
