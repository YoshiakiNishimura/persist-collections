import HistoryHeader

namespace PersistCollectionsProofKernel.HistoryWords
open HistoryFooter (Bytes Format)
open HistoryHeader (Word Fields Header pack unpack)
open HistorySweep (K)
abbrev Small := Aeneas.Std.U32

def encode : Nat → Nat → Bytes
  | 0, _ => []
  | n+1, x => UInt8.ofNat x :: encode n (x / 256)

def decode : Bytes → Nat
  | [] => 0
  | b::bs => b.toNat + 256 * decode bs

theorem width (n x : Nat) : (encode n x).length = n := by
  induction n generalizing x <;> simp [encode, *]

theorem inverse (n x : Nat) (bound : x < 256 ^ n) : decode (encode n x) = x := by
  induction n generalizing x with
  | zero => simp at bound; simp [encode,decode,bound]
  | succ n ih =>
    rw [Nat.pow_succ] at bound
    have next := (Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).mpr bound
    rw [encode,decode,ih _ next]
    change x % 256 + 256 * (x / 256) = x
    exact Nat.mod_add_div _ _

def read64 (bs : Bytes) : K := ⟨BitVec.ofNat 64 (decode bs)⟩
def read32 (bs : Bytes) : Small := ⟨BitVec.ofNat 32 (decode bs)⟩

def wide : Word K 8 where
  write x := encode 8 x.val
  read := read64
  size x := width _ _
  inverse x := by
    apply Aeneas.Std.UScalar.eq_of_val_eq
    change decode (encode 8 x.val) % (2^64) = x.val
    rw [inverse 8 _ x.hBounds]; exact Nat.mod_eq_of_lt x.hBounds

def narrow : Word Small 4 where
  write x := encode 4 x.val
  read := read32
  size x := width _ _
  inverse x := by
    apply Aeneas.Std.UScalar.eq_of_val_eq
    change decode (encode 4 x.val) % (2^32) = x.val
    rw [inverse 4 _ x.hBounds]; exact Nat.mod_eq_of_lt x.hBounds

def fields : Fields := ⟨wide,narrow⟩

theorem bound (bs : Bytes) : decode bs < 256 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    rw [List.length_cons,Nat.pow_succ,decode]
    have small : b.toNat < 256 := b.toBitVec.isLt
    omega

theorem restore (bs : Bytes) : encode bs.length (decode bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,encode,decode]
    have small : b.toNat < 256 := b.toBitVec.isLt
    have low : UInt8.ofNat (b.toNat + 256 * decode bs) = b := by
      apply UInt8.toNat_inj.mp
      change (b.toNat + 256 * decode bs) % 256 = b.toNat
      omega
    rw [low,show (b.toNat + 256 * decode bs) / 256 = decode bs by omega,ih]

theorem canonical64 (bs : Bytes) (len : bs.length = 8) :
    wide.write (read64 bs) = bs := by
  have small : decode bs < 2^64 := by have h := bound bs; rw [len] at h; exact h
  change encode 8 (decode bs % (2^64)) = bs
  rw [Nat.mod_eq_of_lt small,← len,restore]

theorem canonical32 (bs : Bytes) (len : bs.length = 4) :
    narrow.write (read32 bs) = bs := by
  have small : decode bs < 2^32 := by have h := bound bs; rw [len] at h; exact h
  change encode 4 (decode bs % (2^32)) = bs
  rw [Nat.mod_eq_of_lt small,← len,restore]

def format (crc : Bytes → Small) : Format where
  magic := [80,67,68,69,76,84,65,49]
  magicLen := rfl
  size := encode 8 52
  sizeLen := width _ _
  crc bs := narrow.write (crc bs)
  crcLen _ := narrow.size _

theorem header (crc : Bytes → Small) (pre post : Bytes) (h : Header) :
    (HistoryFooter.one (format crc) (pre ++ HistoryFooter.encode (format crc)
      (pack fields h) ++ post) (pre.length + 52)).map (unpack fields) = some h :=
  HistoryHeader.read_header fields (format crc) pre post h

open HistoryFooter (slice)
open Aeneas.Std

def parse (crc : Bytes → Small) (xs : Bytes) (n : Nat) :=
  let bs := slice xs (n - 52) 52
  if 52 ≤ n ∧ bs.length = 52 ∧ slice bs 44 8 = (format crc).magic ∧
      read64 (slice bs 32 8) = 52#u64 ∧ crc (bs.take 40) = read32 (slice bs 40 4)
    then some (bs.take 32) else none

theorem numeric (crc : Bytes → Small) (xs : Bytes) (n : Nat) :
    parse crc xs n = HistoryFooter.one (format crc) xs n := by
  let bs := slice xs (n - 52) 52
  by_cases len : bs.length = 52
  · have size : read64 (slice bs 32 8) = 52#u64 ↔
        slice bs 32 8 = (format crc).size := by
      change _ ↔ _ = wide.write 52#u64
      constructor
      · intro h
        rw [← h,canonical64 _ (by simp [slice,len])]
      · intro h; rw [h]; exact wide.inverse _
    have check : crc (bs.take 40) = read32 (slice bs 40 4) ↔
        (format crc).crc (bs.take 40) = slice bs 40 4 := by
      change _ ↔ narrow.write _ = _
      constructor
      · intro h
        rw [h,canonical32 _ (by simp [slice,len])]
      · intro h; rw [← h]; exact (narrow.inverse _).symm
    unfold parse HistoryFooter.one
    dsimp only
    unfold bs at size check; simp only [size,check]
  · simp only [parse,HistoryFooter.one,show (slice xs (n - 52) 52).length ≠ 52 from len]
    simp

theorem parse_header (crc : Bytes → Small) (pre post : Bytes) (h : Header) :
    (parse crc (pre ++ HistoryFooter.encode (format crc)
      (pack fields h) ++ post) (pre.length + 52)).map (unpack fields) = some h := by
  rw [numeric,header]

def fetch (crc : Bytes → Small) (arenas : Nat → Bytes) (node : HistoryLinks.Node) :=
  (parse crc (arenas node.arena.val) node.address.val).map (fun bs => (unpack fields bs).prev)

theorem walk {crc arenas pin root bs}
    (placed : HistoryFooter.Placed (HistoryHeader.layout fields (format crc) arenas)
      pin root bs) :
    HistoryLinks.walk (fetch crc arenas) pin.generation root =
      some (pin,(HistoryChain.bases bs pin).reverse) := by
  have same : fetch crc arenas =
      HistoryFooter.fetch (HistoryHeader.layout fields (format crc) arenas) := by
    funext node
    rw [fetch,numeric]
    unfold HistoryFooter.fetch HistoryHeader.layout
    dsimp only
    cases HistoryFooter.one (format crc) (arenas node.arena.val) node.address.val <;> rfl
  rw [same]
  exact HistoryFooter.exact_walk placed

end PersistCollectionsProofKernel.HistoryWords
