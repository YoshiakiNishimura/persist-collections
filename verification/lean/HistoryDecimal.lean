import Aeneas
import HistoryNames

namespace PersistCollectionsProofKernel.HistoryDecimal
open Aeneas Aeneas.Std Result
open Maintenance.Allocator.Mutation.Recursive
open ReplicaDecimal HistoryNames HistoryPins

-- Reuse the extracted decimal step, stopping at the most significant digit.
def render : Nat → K → Result (List Std.U8)
  | 0,_ => ok []
  | fuel+1,n => do
    let (q,d) ← replica.generation_digit n
    if q = 0#u64 then ok [d] else
      let prefixDigits ← render fuel q
      ok (prefixDigits ++ [d])

private theorem digit (n : K) :
    ∃ p, replica.generation_digit n = ok p ∧
      p.1.val = n.val / 10 ∧ p.2.val = 48 + n.val % 10 := by
  have h : replica.generation_digit n ⦃ p => p.1.val = n.val / 10 ∧ p.2.val = 48 + n.val % 10 ⦄ := by
    unfold replica.generation_digit
    step
    step
    step
    step
    scalar_tac
  cases e : replica.generation_digit n <;> simp_all

theorem digits (fuel : Nat) (n : K) (pos : 0 < fuel) (fits : n.val < 10^fuel) :
    ∃ ds, render fuel n = ok ds ∧ 0 < ds.length ∧ ds.length ≤ fuel ∧
      (n.val ≠ 0 → (ds.headD 0#u8).val ≠ 48) ∧
      (n.val = 0 → ds.length = 1) ∧
      (∀ x ∈ ds, legal x) ∧ evalDigits ds 0 = n.val := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨⟨q,d⟩,call,hq,hd⟩ := digit n
    change q.val = n.val / 10 at hq
    change d.val = 48 + n.val % 10 at hd
    have good : legal d := by unfold legal; omega
    rw [pow_succ] at fits
    by_cases z : q = 0#u64
    · have zero : q.val = 0 := by rw [z]; rfl
      refine ⟨[d],by simp [render,call,z],by simp,by simp,?_,by simp,by simpa,?_⟩
      · change n.val ≠ 0 → d.val ≠ 48
        omega
      · simp only [evalDigits,List.foldl_cons,List.foldl_nil]; omega
    · have nz : q.val ≠ 0 := fun h => z (UScalar.eq_of_val_eq h)
      have p : 0 < fuel := by
        by_contra h
        have e : fuel = 0 := by omega
        rw [e,pow_zero] at fits
        omega
      obtain ⟨xs,run,len,bound,head,_,valid,eq⟩ := ih q p (by omega)
      refine ⟨xs ++ [d],by simp [render,call,z,run],by simp,by simpa,?_,by omega,?_,?_⟩
      · cases xs with
        | nil => simp at len
        | cons a rest => exact fun _ => head nz
      · simp only [List.mem_append,List.mem_singleton]; grind
      · unfold evalDigits at *
        rw [List.foldl_append,eq,List.foldl_cons,List.foldl_nil]
        omega

theorem canonicalName (g : K) :
    ∃ ds, render 20 g = ok ds ∧ canonical ds g := by
  have b := Planner.bound g
  unfold Planner.limit at b
  obtain ⟨ds,h,pos,len,head,zero,valid,eq⟩ :=
    digits 20 g (by decide) (by norm_num; omega)
  exact ⟨ds,h,pos,len,(em (g.val = 0)).imp zero head,valid,eq⟩

theorem roundtrip (g : K) (ds : Slice Std.U8) (h : render 20 g = ok ds.val) :
    history_gc.history_number Planner.Folding.source ds.val ds.len
      (ds.val.headD 0#u8) = ok (some g) := by
  obtain ⟨xs,call,canon⟩ := canonicalName g
  rw [h] at call
  simp at call
  exact (recognized ds g).mpr (call.symm ▸ canon)

end PersistCollectionsProofKernel.HistoryDecimal
