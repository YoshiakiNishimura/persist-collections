import Std

namespace PersistCollectionsProofKernel.HistoryChecksum
abbrev W := BitVec 32

def bit (x : W) : W := (x >>> 1) ^^^ (0xedb88320#32 &&& (0#32 - (x &&& 1#32)))
def iter (f : W → W) (x : W) := f (f (f (f (f (f (f (f x)))))))
def eight := iter bit

def reference (x : W) (b : UInt8) := eight (x ^^^ b.toBitVec.zeroExtend 32)
def table (i : BitVec 8) := eight (i.zeroExtend 32)
def fast (x : W) (b : UInt8) :=
  (x >>> 8) ^^^ table ((x ^^^ b.toBitVec.zeroExtend 32).extractLsb' 0 8)

theorem shift (x y : W) (h : y &&& 1#32 = 0#32) :
    bit (x ^^^ y) = bit x ^^^ (y >>> 1) := by
  have mask : (x ^^^ y) &&& 1#32 = x &&& 1#32 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hy := congrArg (fun z : W => z.getLsbD i) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor,BitVec.getLsbD_zero] at *
    cases hx : (1#32).getLsbD i <;> simp_all
  unfold bit; rw [mask,BitVec.ushiftRight_xor_distrib, BitVec.xor_assoc, BitVec.xor_comm (y >>> 1), ← BitVec.xor_assoc]

theorem upper (i : Nat) : (0xffffff00#32).getLsbD i = decide (8 ≤ i ∧ i < 32) := by
  by_cases h : i < 32
  · exact (show ∀ j : Fin 32, (0xffffff00#32).getLsbD j.val = decide (8 ≤ j.val ∧ j.val < 32) by decide) ⟨i,h⟩
  · simp [h,BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_lt h)]

theorem split (x : W) (b : BitVec 8) :
    x ^^^ b.zeroExtend 32 = ((x ^^^ b.zeroExtend 32).extractLsb' 0 8).zeroExtend 32 ^^^ (x &&& 0xffffff00#32) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp; rw [upper]
  by_cases h : i < 8
  · simp [hi,h,Nat.not_le.mpr h]
  · simp [hi,h,Nat.le_of_not_lt h]



theorem eight_shift (f : W → W)
    (law : ∀ a y : W, y &&& 1#32 = 0#32 → f (a ^^^ y) = f a ^^^ (y >>> 1))
    (a x : W) : iter f (a ^^^ (x &&& 0xffffff00#32)) = iter f a ^^^ (x >>> 8) := by
  unfold iter
  iterate 8 (rw [law]; case a => apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [upper]; omega)
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [upper]; intro hx
  apply Nat.lt_of_not_ge; intro h; rw [BitVec.getLsbD_of_ge x _ h] at hx; contradiction

theorem general (f : W → W)
    (law : ∀ a y : W, y &&& 1#32 = 0#32 → f (a ^^^ y) = f a ^^^ (y >>> 1))
    (x : W) (b : BitVec 8) :
    (x >>> 8) ^^^ iter f (((x ^^^ b.zeroExtend 32).extractLsb' 0 8).zeroExtend 32) =
    iter f (x ^^^ b.zeroExtend 32) := by
  conv => rhs; rw [split x b,eight_shift f law]
  exact BitVec.xor_comm _ _

theorem step (x : W) (b : UInt8) : fast x b = reference x b :=
  general bit shift x b.toBitVec

theorem same (bytes : List UInt8) (x : W) :
    bytes.foldl fast x = bytes.foldl reference x := by
  exact congrArg (fun f => bytes.foldl f x) (funext fun a => funext fun b => step a b)

def checksum (f : W → UInt8 → W) (bytes : List UInt8) :=
  ~~~(bytes.foldl f 0xffffffff#32)

theorem compatible : checksum fast = checksum reference :=
  congrArg checksum (funext fun a => funext fun b => step a b)

end PersistCollectionsProofKernel.HistoryChecksum
