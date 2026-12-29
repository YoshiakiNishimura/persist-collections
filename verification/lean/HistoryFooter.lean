import HistoryChain

namespace PersistCollectionsProofKernel.HistoryFooter
open HistoryLinks (Node)
abbrev Bytes := List UInt8
def slice (xs : Bytes) (off len : Nat) := (xs.drop off).take len

-- While the anchor holds the sidecar fixed, the exact-length positional
-- read at the checked offset delivers the same bytes as reading to EOF.
theorem indexSuffix (file : Bytes) (n : Nat) (fits : n ≤ file.length) :
    slice file (file.length - n) n = file.drop (file.length - n) := by
  unfold slice
  apply List.take_of_length_le
  rw [List.length_drop]
  omega

-- Abstract little-endian fields and deterministic checksum. No assumption
-- that the checksum detects every corruption.
structure Format where
  magic : Bytes
  magicLen : magic.length = 8
  size : Bytes
  sizeLen : size.length = 8
  crc : Bytes → Bytes
  crcLen : ∀ b, (crc b).length = 4

def two (f : Format) (xs : Bytes) (endPos : Nat) : Option Bytes :=
  let trailer := slice xs (endPos - 20) 20
  let body := slice xs (endPos - 52) 40
  if 52 ≤ endPos ∧ trailer.length = 20 ∧ body.length = 40 ∧
      slice trailer 12 8 = f.magic ∧ trailer.take 8 = f.size ∧
      f.crc body = slice trailer 8 4 then some (body.take 32) else none

def one (f : Format) (xs : Bytes) (endPos : Nat) : Option Bytes :=
  let footer := slice xs (endPos - 52) 52
  if 52 ≤ endPos ∧ footer.length = 52 ∧ slice footer 44 8 = f.magic ∧
      slice footer 32 8 = f.size ∧ f.crc (footer.take 40) = slice footer 40 4
    then some (footer.take 32) else none

theorem same (f : Format) (xs : Bytes) (n : Nat) : one f xs n = two f xs n := by
  by_cases h : 52 ≤ n
  · have eq : n - 20 = n - 52 + 32 := by omega
    have len : min 52 (xs.length - (n - 52)) = 52 ↔
        min 20 (xs.length - (n - 20)) = 20 ∧ min 40 (xs.length - (n - 52)) = 40 := by omega
    simp only [one,two,slice,List.length_take,List.length_drop,len,h,
      List.drop_take,List.take_take,List.drop_drop,eq]
    simp [Nat.add_assoc,and_assoc]
  · simp [one,two,h]

def encode (f : Format) (header : Bytes) :=
  header ++ f.size ++ f.crc (header ++ f.size) ++ f.magic

theorem roundtrip (f : Format) (pre header post : Bytes) (len : header.length = 32) :
    one f (pre ++ encode f header ++ post) (pre.length + 52) = some header := by
  let body := header ++ f.size
  let crc := f.crc body
  have bl : body.length = 40 := by simp [body,len,f.sizeLen]
  have cl : crc.length = 4 := f.crcLen _
  have beforeMagic : (body ++ crc).length = 44 := by simp [bl,cl]
  have total : (encode f header).length = 52 := by
    simp [encode,len,f.sizeLen,f.crcLen,f.magicLen]
  have cut : slice (pre ++ encode f header ++ post) (pre.length + 52 - 52) 52 =
      encode f header := by
    rw [slice,Nat.add_sub_cancel,List.append_assoc,List.drop_left,← total,List.take_left]
  have magic : slice (encode f header) 44 8 = f.magic := by
    change slice ((body ++ crc) ++ f.magic) 44 8 = _
    rw [slice,← beforeMagic,List.drop_left,← f.magicLen,List.take_length]
  have check : slice (encode f header) 40 4 = crc := by
    change slice ((body ++ crc) ++ f.magic) 40 4 = _
    rw [slice,List.append_assoc,← bl,List.drop_left,← cl,List.take_left]
  have size : slice (encode f header) 32 8 = f.size := by
    simp only [slice,encode,List.append_assoc]
    rw [← len,List.drop_left,← f.sizeLen,List.take_left]
  have first : (encode f header).take 40 = body := by
    change ((body ++ crc) ++ f.magic).take 40 = _
    rw [List.append_assoc,← bl,List.take_left]
  have head : (encode f header).take 32 = header := by
    simp only [encode,List.append_assoc]
    rw [← len,List.take_left]
  simp only [one,cut,total,magic,size,first,check,head]; simp [crc]

open HistoryLinks (ValidLink walk)
open HistoryBuckets (Batch)
open HistoryChain (Published bases)

structure Layout extends Format where
  arenaBytes : Nat → Bytes
  decode : Bytes → Option Node

def fetch (f : Layout) (x : Node) : Option Node :=
  (one f.toFormat (f.arenaBytes x.arena.val) x.address.val).bind f.decode

inductive Placed (f : Layout) (pin : Node) : Node → List Batch → Prop where
  | start (older : List Batch) (past : ∀ b ∈ older, b.base < pin.generation.val) :
      Placed f pin pin older
  | step {prev bs} (prior : Placed f pin prev bs) (root : Node) (b : Batch)
      (base : b.base = prev.generation.val)
      (link : ValidLink pin.generation root prev)
      (pre header post : Bytes) (width : header.length = 32)
      (fields : f.decode header = some prev)
      (stored : f.arenaBytes root.arena.val = pre ++ encode f.toFormat header ++ post)
      (pos : root.address.val = pre.length + 52) :
      Placed f pin root (bs ++ [b])

theorem published {f pin root bs} (p : Placed f pin root bs) :
    Published (fetch f) pin root bs := by
  induction p with
  | start older past => exact .start older past
  | step _ root b base link pre header post width fields stored pos ih =>
    apply Published.step ih root b base link
    rw [fetch,stored,pos,roundtrip _ _ _ _ width]
    exact fields

theorem exact_walk {f pin root bs} (p : Placed f pin root bs) :
    walk (fetch f) pin.generation root = some (pin,(bases bs pin).reverse) :=
  HistoryChain.exact_walk (published p)

end PersistCollectionsProofKernel.HistoryFooter
