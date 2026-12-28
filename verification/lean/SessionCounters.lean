import SessionCache

namespace PersistCollectionsProofKernel.SessionCache
open Aeneas Aeneas.Std Result

theorem eventSpec (n : Std.U64) :
    ∃ r, cache_event n = ok r ∧ r.val = min 18446744073709551615 (n.val + 1) := by
  refine ⟨_,rfl,?_⟩
  simp only [core.num.U64.saturating_add,UScalar.saturating_add,UScalar.val,BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by scalar_tac)]
  rw [UScalar.max_UScalarTy_U64_eq,U64.max_eq]
  rfl

def releasePrefix : List Std.Usize → Std.Usize → Result Std.Usize
  | [], u => ok u
  | x::xs, u => cache_release u x >>= releasePrefix xs

def total (xs : List Std.Usize) := (xs.map (fun x => x.val)).sum

theorem releaseSpec (xs : List Std.Usize) (u : Std.Usize) (k : Nat) (h : u.val = total xs) :
    ∃ r, releasePrefix (xs.take k) u = ok r ∧ r.val = total (xs.drop k) := by
  induction xs generalizing u k with
  | nil => exact ⟨u,by simp [releasePrefix],by simpa using h⟩
  | cons x xs ih =>
    cases k with
    | zero => exact ⟨u,rfl,h⟩
    | succ k =>
      have sum : u.val = x.val + total xs := by simpa [total] using h
      have sub := UScalar.sub_spec (x := u) (y := x) (by omega)
      cases e : u - x with
      | ret z =>
        rw [e] at sub
        simp at sub
        have val : z.val = u.val - x.val := sub.1
        simpa [releasePrefix,cache_release,e] using ih z k (by omega)
      | _ => rw [e] at sub; simp at sub

def account (p : Nat) (b q u : Std.Usize) (xs : List Std.Usize) : Result Std.Usize :=
  if p = 0 ∨ b.val < q.val then ok u else
    let k := evictions p b.val q.val (xs.map (fun x => x.val))
    releasePrefix (xs.take k) u >>= fun v => cache_reserve v q

theorem exactBytes (p : Nat) (b q u : Std.Usize) (xs : List Std.Usize)
    (h : u.val = total xs) :
    ∃ r, account p b q u xs = ok r ∧
      r.val = (admit p b.val (xs.map (fun x => x.val)) q.val).sum := by
  unfold account admit
  split
  · exact ⟨u,rfl,h⟩
  next guard =>
    let ys := xs.map (fun x => x.val)
    let k := evictions p b.val q.val ys
    obtain ⟨rem,rel,val⟩ := releaseSpec xs u k h
    have size : rem.val = (ys.drop k).sum := by simpa [ys,total,List.map_drop] using val
    have fitsBound : (ys.drop k).sum + q.val ≤ b.val :=
      (minimal p b.val q.val ys (by omega) (by omega)).2.1.2
    have maxB : b.val ≤ UScalar.max UScalarTy.Usize := by scalar_tac
    have add := UScalar.add_spec (x := rem) (y := q) (by omega)
    change ∃ r, (releasePrefix (xs.take k) u >>= fun v => cache_reserve v q) = ok r ∧
      r.val = (ys.drop k ++ [q.val]).sum
    rw [rel]
    simp [cache_reserve]
    cases e : rem + q with
    | ret z =>
      rw [e] at add
      simp at add
      exact ⟨z,rfl,by simp [add,size]⟩
    | _ => rw [e] at add; simp at add

def events : Nat → Std.U64 → Result Std.U64
  | 0, c => ok c
  | n+1, c => cache_event c >>= events n

theorem eventsSpec (n : Nat) (c : Std.U64) :
    ∃ r, events n c = ok r ∧ r.val = min 18446744073709551615 (c.val + n) := by
  induction n generalizing c with
  | zero =>
    have bound : c.val ≤ 18446744073709551615 := by scalar_tac
    exact ⟨c,rfl,by omega⟩
  | succ n ih =>
    obtain ⟨next,e,v⟩ := eventSpec c
    obtain ⟨r,eq,val⟩ := ih next
    exact ⟨r,by simp [events,e,eq],by omega⟩

end PersistCollectionsProofKernel.SessionCache
