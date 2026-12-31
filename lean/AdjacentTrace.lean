import Std

namespace PersistCollections.Bench.AdjacentTrace

-- The same permutation drives both workloads in tools/bench/src/experiments/insert.rs.
def point (i : Nat) := (7919 * i + 17) % 100000

theorem point_injective {i j : Nat} (hi : i < 100000) (hj : j < 100000)
    (same : point i = point j) : i = j := by
  unfold point at same
  have eq : i + 17679 * ((7919 * j + 17) / 100000) * 100000 + 1400 * i * 100000 =
      j + 17679 * ((7919 * i + 17) / 100000) * 100000 + 1400 * j * 100000 := by
    omega
  have multiple : i % 100000 = j % 100000 := by
    have h := congrArg (fun n => n % 100000) eq
    simpa only [Nat.add_mul_mod_self_right] using h
  simpa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using multiple

theorem adjacent {i j : Nat} (hi : i < 1024) (hj : j < 1024) (hne : i ≠ j) :
    point i < 100000 ∧ 2 * point i + 1 ≠ 2 * point j ∧
    2 * point i + 1 ≠ 2 * point j + 1 ∧ 2 * point i ≠ 2 * point j := by
  have bounded : point i < 100000 := Nat.mod_lt _ (by decide)
  have distinct : point i ≠ point j :=
    fun h => hne (point_injective (by omega) (by omega) h)
  omega

end PersistCollections.Bench.AdjacentTrace
