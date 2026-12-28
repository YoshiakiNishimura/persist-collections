import HistoryFooter

namespace PersistCollectionsProofKernel.HistoryHeader
open HistoryFooter (Bytes Layout Format encode Placed)
open HistoryLinks (Node ValidLink)
open HistorySweep (K)
open HistoryBuckets (Batch)

structure Word (α : Type) (width : Nat) where
  write : α → Bytes
  read : Bytes → α
  size : ∀ x, (write x).length = width
  inverse : ∀ x, read (write x) = x

structure Fields where
  wide : Word K 8
  narrow : Word Aeneas.Std.U32 4

structure Header where
  prev : Node
  indexLen : K
  indexCRC : Aeneas.Std.U32

def pack (f : Fields) (h : Header) : Bytes :=
  f.wide.write h.prev.generation ++ (f.narrow.write h.prev.arena ++
    (f.wide.write h.prev.address ++ (f.wide.write h.indexLen ++
    f.narrow.write h.indexCRC)))

def unpack (f : Fields) (bs : Bytes) : Header :=
  ⟨⟨f.wide.read (bs.take 8),f.narrow.read ((bs.drop 8).take 4),
     f.wide.read ((bs.drop 12).take 8)⟩,
    f.wide.read ((bs.drop 20).take 8),f.narrow.read ((bs.drop 28).take 4)⟩

theorem width (f : Fields) (h : Header) : (pack f h).length = 32 := by
  simp [pack,f.wide.size,f.narrow.size]

theorem cut {α n} (w : Word α n) (x : α) (ys : Bytes) :
    (w.write x ++ ys).drop n = ys ∧ w.read ((w.write x ++ ys).take n) = x := by
  constructor
  · simpa only [w.size] using List.drop_left (l₁ := w.write x) (l₂ := ys)
  · have h : (w.write x ++ ys).take n = w.write x := by
      simpa only [w.size] using List.take_left (l₁ := w.write x) (l₂ := ys)
    rw [h,w.inverse]

theorem roundtrip (f : Fields) (h : Header) : unpack f (pack f h) = h := by
  have one := cut f.wide h.prev.generation (f.narrow.write h.prev.arena ++
    (f.wide.write h.prev.address ++ (f.wide.write h.indexLen ++ f.narrow.write h.indexCRC)))
  have two := cut f.narrow h.prev.arena (f.wide.write h.prev.address ++
    (f.wide.write h.indexLen ++ f.narrow.write h.indexCRC))
  have three := cut f.wide h.prev.address (f.wide.write h.indexLen ++ f.narrow.write h.indexCRC)
  have four := cut f.wide h.indexLen (f.narrow.write h.indexCRC)
  have d12 : (pack f h).drop 12 = _ :=
    (List.drop_drop (l := pack f h) (i := 4) (j := 8)).symm
  have d20 : (pack f h).drop 20 = _ :=
    (List.drop_drop (l := pack f h) (i := 8) (j := 12)).symm
  have d28 : (pack f h).drop 28 = _ :=
    (List.drop_drop (l := pack f h) (i := 8) (j := 20)).symm
  rw [unpack,d28,d20,d12,pack,one.2,one.1,two.2,two.1,three.2,three.1,four.2,four.1,
    List.take_of_length_le (by rw [f.narrow.size]),f.narrow.inverse]

def layout (f : Fields) (fmt : Format) (arenas : Nat → Bytes) : Layout :=
  ⟨fmt,arenas,fun bs => some (unpack f bs).prev⟩

theorem read_header (f : Fields) (fmt : Format) (pre post : Bytes) (h : Header) :
    (HistoryFooter.one fmt (pre ++ encode fmt (pack f h) ++ post)
      (pre.length + 52)).map (unpack f) = some h := by
  rw [HistoryFooter.roundtrip _ _ _ _ (width f h),Option.map_some,roundtrip]

theorem publish {f fmt arenas pin prev bs}
    (prior : Placed (layout f fmt arenas) pin prev bs) (root : Node) (b : Batch)
    (base : b.base = prev.generation.val) (link : ValidLink pin.generation root prev)
    (pre post : Bytes) (size : K) (crc : Aeneas.Std.U32)
    (stored : arenas root.arena.val =
      pre ++ encode fmt (pack f ⟨prev,size,crc⟩) ++ post)
    (pos : root.address.val = pre.length + 52) :
    Placed (layout f fmt arenas) pin root (bs ++ [b]) := by
  apply Placed.step prior root b base link pre _ post (width f ⟨prev,size,crc⟩) _ stored pos
  simp [layout,roundtrip]

end PersistCollectionsProofKernel.HistoryHeader
