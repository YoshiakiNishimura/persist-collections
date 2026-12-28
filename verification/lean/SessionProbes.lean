import SessionCounters

namespace PersistCollectionsProofKernel.SessionCache
open Aeneas Aeneas.Std Result

-- Each probe captures residency before routing, eviction or admission.
structure Probe where
  address : Nat
  keys : List Nat
  charges : Charges
  valid : aligned keys charges
  failed : Bool

def resident (p : Probe) := (p.charges p.address).isSome

theorem classified (p : Probe) : resident p = true ↔ p.address ∈ p.keys := by
  simp [resident, Option.isSome_iff_ne_none, p.valid.2]

-- Only the attempted prefix of one lookup is observable.
def attempted : List Probe → List Bool
  | [] => []
  | p::ps => decide (p.address ∈ p.keys) :: (if p.failed then [] else attempted ps)

def run : List Probe → Std.U64 → Std.U64 → Result (Std.U64 × Std.U64)
  | [], h, m => ok (h,m)
  | p::ps, h, m => cache_probe h m (resident p) >>= fun pair =>
      if p.failed then ok pair else run ps pair.1 pair.2

theorem probeSpec (p : Probe) (h m : Std.U64) :
    ∃ a b, cache_probe h m (resident p) = ok (a,b) ∧
      a.val = min 18446744073709551615 (h.val + if p.address ∈ p.keys then 1 else 0) ∧
      b.val = min 18446744073709551615 (m.val + if p.address ∈ p.keys then 0 else 1) := by
  by_cases hit : p.address ∈ p.keys
  · obtain ⟨a,e,v⟩ := eventSpec h
    have bound : m.val ≤ 18446744073709551615 := by scalar_tac
    exact ⟨a,m,by simp [cache_probe,classified,hit,e],by simp [hit,v],by simp [hit,bound]⟩
  · obtain ⟨b,e,v⟩ := eventSpec m
    have bound : h.val ≤ 18446744073709551615 := by scalar_tac
    exact ⟨h,b,by simp [cache_probe,classified,hit,e],by simp [hit,bound],by simp [hit,v]⟩

theorem traceSpec (ps : List Probe) (h m : Std.U64) :
    ∃ a b, run ps h m = ok (a,b) ∧
      a.val = min 18446744073709551615 (h.val + (attempted ps).count true) ∧
      b.val = min 18446744073709551615 (m.val + (attempted ps).count false) := by
  induction ps generalizing h m with
  | nil =>
    have bh : h.val ≤ 18446744073709551615 := by scalar_tac
    have bm : m.val ≤ 18446744073709551615 := by scalar_tac
    exact ⟨h,m,rfl,by simp [attempted,bh],by simp [attempted,bm]⟩
  | cons p ps ih =>
    obtain ⟨a,b,e,x,y⟩ := probeSpec p h m
    cases f : p.failed with
    | true =>
      refine ⟨a,b,by simp [run,e,f],?_⟩
      by_cases hit : p.address ∈ p.keys <;> simp [attempted,f,hit] at x y ⊢ <;> omega
    | false =>
      obtain ⟨c,d,r,u,v⟩ := ih a b
      refine ⟨c,d,by simp [run,e,f,r],?_⟩
      by_cases hit : p.address ∈ p.keys <;> simp [attempted,f,hit] at x y ⊢ <;> omega

theorem partition (xs : List Bool) : xs.count true + xs.count false = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp <;> omega

theorem exactTotal (ps : List Probe) (h m : Std.U64)
    (roomH : h.val + (attempted ps).count true ≤ 18446744073709551615)
    (roomM : m.val + (attempted ps).count false ≤ 18446744073709551615) :
    ∃ a b, run ps h m = ok (a,b) ∧
      a.val + b.val = h.val + m.val + (attempted ps).length := by
  obtain ⟨a,b,e,x,y⟩ := traceSpec ps h m
  have := partition (attempted ps)
  exact ⟨a,b,e,by omega⟩

end PersistCollectionsProofKernel.SessionCache
