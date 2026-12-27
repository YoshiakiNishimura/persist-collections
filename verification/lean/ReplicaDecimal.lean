import Folding
namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaDecimal
open Aeneas Aeneas.Std Result
open scoped Classical
noncomputable section
open Planner Planner.Folding

def advance (acc : Option Std.U64) (x : Std.U8) :=
  if x.val < 48 ∨ 57 < x.val then none
  else acc.bind fun a => checked (10*a.val + (x.val-48))

theorem timesTen (a : Std.U64) :
    U64.checked_mul a 10#u64 = checked (10*a.val) := by
  have spec := U64.checked_mul_bv_spec a 10#u64
  cases eq : U64.checked_mul a 10#u64 with
  | none =>
    rw [eq,U64.max_eq] at spec
    change limit < a.val * 10 at spec
    simp [checked,Nat.mul_comm 10,not_le.mpr spec]
  | some b =>
    rw [eq,U64.max_eq] at spec
    have h : 10*a.val ≤ limit := by rw [Nat.mul_comm]; exact spec.1
    rw [checked,ite_eq_left h]
    exact congrArg some (UScalar.eq_of_val_eq (spec.2.1.trans
      ((Nat.mul_comm _ _).trans (checked_val _ h).symm)))

theorem digitStep (a : Option Std.U64) (x : Std.U8) :
    replica.DecimalDigit.Insts.Persist_collections_proof_kernelFoldingStepU8OptionU64.apply () a x =
      ok (advance a x) := by
  unfold replica.DecimalDigit.Insts.Persist_collections_proof_kernelFoldingStepU8OptionU64.apply
  split
  next h => exact (by simp [advance,show x.val < 48 from h])
  next lo =>
    split
    next h => exact (by simp [advance,show 57 < x.val from h])
    next hi =>
      have lower : ¬ x.val < 48 := lo
      have upper : ¬ 57 < x.val := hi
      cases a with
      | none => simp [advance,lower,upper]
      | some a =>
        obtain ⟨d,sub,v⟩ := subS x 48#u8 (Nat.le_of_not_gt lo)
        have cast : (UScalar.cast .U64 d).val = x.val-48 := by
          rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt,v]
          · rfl
          · exact lt_trans d.hBounds (by decide)
        have add := plus_checked (10*a.val) (UScalar.cast .U64 d)
        rw [cast] at add
        simp only [advance,lower,upper,or_self,ite_false,Option.bind_some,sub,bind_ok,timesTen]
        unfold plus at add
        cases eq : checked (10*a.val) <;> rw [eq] at add <;> simp [← add,lift]

def legal (x : Std.U8) := 48 ≤ x.val ∧ x.val ≤ 57

theorem advanceChecked (m : Nat) (x : Std.U8) (good : legal x) :
    advance (checked m) x = checked (10*m+(x.val-48)) := by
  have lo := not_lt.mpr good.1
  have hi := not_lt.mpr good.2
  simp only [advance,lo,hi,or_self,ite_false]
  by_cases h : m ≤ limit
  · simp only [checked,ite_eq_left h,Option.bind_some,checked_val _ h]
  · simp [checked,h,show ¬10*m+(x.val-48) ≤ limit by omega]

def evalDigits (xs : List Std.U8) (m : Nat) :=
  xs.foldl (fun n x => 10*n+(x.val-48)) m

theorem foldChecked (xs : List Std.U8) (m : Nat) :
    xs.foldl advance (checked m) =
      if ∀ x ∈ xs, legal x then checked (evalDigits xs m) else none := by
  have dead (ys : List Std.U8) : ys.foldl advance none = none := by
    induction ys with
    | nil => rfl
    | cons x ys ih =>
      have skip : advance none x = none := by simp [advance]
      rw [List.foldl_cons,skip,ih]
  induction xs generalizing m with
  | nil => simp [evalDigits]
  | cons x xs ih =>
    by_cases good : legal x
    · rw [List.foldl_cons,advanceChecked m x good,ih]
      simp [evalDigits,good]
    · have fail : x.val < 48 ∨ 57 < x.val := by unfold legal at good; omega
      have stop : advance (checked m) x = none := by simp [advance,fail]
      rw [List.foldl_cons,stop,dead]
      simp [good]

def nonzero (w : Option Std.U64) := w.filter (fun n => decide (n.val ≠ 0))

theorem number (xs : List Std.U8) (len : Std.Usize) :
    replica.generation_number source xs len =
      ok (if len.val = 20 ∧ ∀ x ∈ xs, legal x then nonzero (checked (evalDigits xs 0)) else none) := by
  have folded := Planner.Folding.run
    replica.DecimalDigit.Insts.Persist_collections_proof_kernelFoldingStepU8OptionU64
    () advance digitStep xs (some 0#u64)
  rw [replica.generation_number]
  split
  next h =>
    have ne : len.val ≠ 20 := by simpa using h
    simp [ne]
  next h =>
    have same : len.val = 20 := by simpa using h
    rw [folded,bind_ok]
    have f : xs.foldl advance (some 0#u64) = _ := foldChecked xs 0
    rw [f]
    by_cases good : ∀ x ∈ xs, legal x
    · rw [ite_eq_left good,ite_eq_left ⟨same,good⟩]
      cases checked (evalDigits xs 0) with
      | none => rfl
      | some i =>
        simp only
        split
        · rfl
        · rename_i _ ne
          have nz : i.val ≠ 0 := fun eq => ne (UScalar.eq_of_val_eq eq)
          simp [nonzero,Option.filter,nz]
    · simp [good]

theorem numberIff (xs : List Std.U8) (len : Std.Usize) (w : Std.U64) :
    replica.generation_number source xs len = ok (some w) ↔
    len.val = 20 ∧ (∀ x ∈ xs, legal x) ∧ w.val ≠ 0 ∧ evalDigits xs 0 = w.val := by
  rw [number]
  by_cases h : len.val = 20 ∧ ∀ x ∈ xs, legal x
  · rw [ite_eq_left h]
    have bound := Planner.bound w
    by_cases small : evalDigits xs 0 ≤ limit
    · simp only [checked,ite_eq_left small,nonzero,Option.filter,checked_val _ small]
      split_ifs <;> simp_all; grind [UScalar.eq_of_val_eq,checked_val]
    · simp [checked,small,nonzero,show evalDigits xs 0 ≠ w.val by omega]
  · rw [ite_eq_right h]; simp; tauto

theorem sliceNumber (digits : Slice Std.U8) (w : Std.U64) :
    replica.generation_number source digits.val digits.len = ok (some w) ↔
      digits.val.length = 20 ∧ (∀ x ∈ digits.val, legal x) ∧
      w.val ≠ 0 ∧ evalDigits digits.val 0 = w.val := by
  rw [numberIff]
  simp

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaDecimal
