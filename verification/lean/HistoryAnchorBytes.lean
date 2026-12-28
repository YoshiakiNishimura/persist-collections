import HistoryAnchor

namespace PersistCollectionsProofKernel.HistoryAnchorBytes
open HistoryLinks (Node)
open HistoryFooter (Bytes)
open HistoryWords (Small wide narrow)
open HistorySweep (K)
open HistoryTable (crc)
open HistoryAnchor (Slots slot publish Current recover Outcome selected)

structure Anchor where
  node : Node
  schema : K
  extent : K
  manifestLen : Small

def tag : Bytes := [80,67,82,65,78,67,72,49,2,0,0,0]

def body (a : Anchor) :=
  tag ++ (narrow.write a.node.arena ++ (wide.write a.schema ++
    (wide.write a.node.generation ++ (wide.write a.extent ++
    (wide.write a.node.address ++ narrow.write a.manifestLen)))))

def record (a : Anchor) := body a ++ narrow.write (crc (body a))
def encode (a : Anchor) := record a ++ List.replicate 8 0

def fields (bs : Bytes) : Anchor :=
  let a := bs.drop 12
  let s := a.drop 4
  let g := s.drop 8
  let e := g.drop 8
  let m := e.drop 8
  ⟨⟨wide.read (g.take 8),narrow.read (a.take 4),wide.read (m.take 8)⟩,
    wide.read (s.take 8),wide.read (e.take 8),narrow.read (m.drop 8)⟩

def decode (bs : Bytes) : Option Anchor :=
  let data := bs.take 52
  if data.take 12 = tag ∧ narrow.read (bs.drop 52) = crc data then some (fields data)
  else none

def read (bs : Bytes) := decode (bs.take 56)

theorem tagSize : tag.length = 12 := rfl

theorem bodySize (a : Anchor) : (body a).length = 52 := by
  simp [body,tagSize,narrow.size,wide.size]

theorem recordSize (a : Anchor) : (record a).length = 56 := by
  simp [record,bodySize,narrow.size]

theorem inverse (a : Anchor) : decode (record a) = some a := by
  have left : (record a).take 52 = body a := by
    rw [record,← bodySize a,List.take_left]
  have right : (record a).drop 52 = narrow.write (crc (body a)) := by
    rw [record,← bodySize a,List.drop_left]
  have first : (body a).take 12 = tag := by rw [body,← tagSize,List.take_left]
  rw [decode]
  simp only [left,right,first,narrow.inverse,and_self,ite_true]
  have skip : (body a).drop 12 = _ := List.drop_left (l₁ := tag)
    (l₂ := narrow.write a.node.arena ++ (wide.write a.schema ++
      (wide.write a.node.generation ++ (wide.write a.extent ++
      (wide.write a.node.address ++ narrow.write a.manifestLen)))))
  simp only [fields,skip,(HistoryHeader.cut narrow _ _).1,(HistoryHeader.cut narrow _ _).2,
    (HistoryHeader.cut wide _ _).1,(HistoryHeader.cut wide _ _).2,narrow.inverse]

def torn (old : Bytes) (a : Anchor) (n : Nat) := (encode a).take n ++ old.drop n

theorem installed (old : Bytes) (a : Anchor) (n : Nat) (full : 56 ≤ n) :
    read (torn old a n) = some a := by
  have len : (encode a).length = 64 := by simp [encode,recordSize]
  rw [read,torn,List.take_append_of_le_length (by rw [List.length_take,len]; omega),
    List.take_take,Nat.min_eq_left full,encode,← recordSize a,List.take_left,inverse]

theorem unchanged (old : Bytes) (a : Anchor) (n : Nat)
    (same : (encode a).take n = old.take n) :
    read (torn old a n) = read old := by
  rw [torn,same,List.take_append_drop]

def node (bs : Bytes) := (read bs).map Anchor.node

theorem boundary (s : Slots) (x : Node) (ok : Current s x) (old : Bytes)
    (a : Anchor) (next : a.node.generation.val = x.generation.val + 1)
    (prior : s (slot a.node) = node old) (n : Nat)
    (mixed : n < 56 → (encode a).take n ≠ old.take n →
      read (torn old a n) ≠ some a → read (torn old a n) = none) :
    let after := fun i => if i = slot a.node then node (torn old a n) else s i
    recover after = some x ∨ recover after = some a.node := by
  intro after
  by_cases same : (encode a).take n = old.take n
  · have eq : after = s := by
      funext i
      by_cases h : i = slot a.node
      · simp [after,h,node,unchanged old a n same,prior]
      · simp [after,h]
    exact .inl (eq ▸ HistoryAnchor.reads ok)
  by_cases done : read (torn old a n) = some a
  · have eq : after = publish s a.node .installed := by
      funext i; simp [after,publish,node,done]
    rw [eq]
    exact .inr (HistoryAnchor.reads (HistoryAnchor.preserves ok next .installed))
  have cut : n < 56 := Nat.lt_of_not_ge (fun h => done (installed old a n h))
  have eq : after = publish s a.node .rejected := by
    funext i; simp [after,publish,node,mixed cut same done]
  rw [eq]
  exact .inl (HistoryAnchor.reads (HistoryAnchor.preserves ok next .rejected))

def blank : Bytes := List.replicate 64 0

def slots (image : Bytes) : Slots := fun i =>
  node ((image.drop (64 * i)).take 64)

theorem recordWidth (a : Anchor) : (encode a).length = 64 := by
  simp [encode,recordSize]

theorem zero : node blank = none := by
  have bad : ((blank.take 56).take 52).take 12 ≠ tag := by decide
  simp only [node,read,decode,bad,false_and,ite_false,Option.map_none]

theorem first (a : Anchor) (gen : a.node.generation.val = 1) :
    Current (slots (blank ++ encode a)) a.node := by
  have odd : slot a.node = 1 := by simp [slot,gen]
  have len : blank.length = 64 := rfl
  have left : slots (blank ++ encode a) 0 = none := by
    change node ((blank ++ encode a).take 64) = none
    rw [← len,List.take_left,zero]
  constructor
  · rw [odd]
    change node (((blank ++ encode a).drop 64).take 64) = _
    have right : (blank ++ encode a).drop 64 = encode a := by rw [← len,List.drop_left]
    rw [right,List.take_of_length_le (recordWidth a).le,node,read,encode,
      ← recordSize a,List.take_left,inverse]
    rfl
  · intro i y ne got
    rw [odd] at ne
    by_cases h : i = 0
    · rw [h,left] at got; contradiction
    have endPos : (blank ++ encode a).length ≤ 64*i := by rw [List.length_append,len,recordWidth]; omega
    rw [slots,List.drop_eq_nil_of_le endPos] at got
    contradiction

theorem bootstrap (a : Anchor) (gen : a.node.generation.val = 1)
    (image : Bytes) (atomic : image = blank ++ blank ∨ image = blank ++ encode a) :
    recover (slots image) = none ∨
      (recover (slots image) = some a.node ∧ Current (slots image) a.node) := by
  rcases atomic with rfl | rfl
  · left
    change HistoryAnchor.newest (node blank) (node blank) = none
    rw [zero]; rfl
  · exact .inr ⟨HistoryAnchor.reads (first a gen),first a gen⟩

end PersistCollectionsProofKernel.HistoryAnchorBytes
