import HistoryPublishedSweep

namespace PersistCollectionsProofKernel.HistoryArenaAppend
open HistoryPublishedSweep HistoryLinks HistoryFooter HistoryBuckets
open Aeneas Aeneas.Std
abbrev Arenas := Nat → Bytes

-- Files here end at their logical tails. No truncation or arena recycling.
def extend (a : Arenas) (target : Nat) (suffix : Bytes) : Arenas :=
  fun n => a n ++ (if n = target then suffix else [])

theorem preserve {a pin root bs} (w : Written a pin root bs) (target : Nat) (suffix : Bytes) :
    Written (extend a target suffix) pin root bs := by
  induction w with
  | start older past => exact .start older past
  | append _ r b base link pre post size crc stored pos ih =>
    apply Written.append ih r b base link pre
      (post ++ (if r.arena.val = target then suffix else [])) size crc _ pos
    simp only [extend,stored,List.append_assoc]

def footer (prev : Node) (size : K) (crc : Std.U32) :=
  encode (HistoryWords.format HistoryTable.previous)
    (HistoryHeader.pack HistoryWords.fields ⟨prev,size,crc⟩)

theorem width (prev : Node) (size : K) (crc : Std.U32) :
    (footer prev size crc).length = 52 := by
  let f := HistoryWords.format HistoryTable.previous
  change (encode f _).length = 52
  simp only [encode,List.length_append,HistoryHeader.width,f.sizeLen,f.crcLen,f.magicLen]

theorem interrupted {a pin root bs} (w : Written a pin root bs)
    (target : Nat) (bytes : Bytes) (n : Nat) :
    walk (HistoryWords.fetch HistoryTable.crc (extend a target (bytes.take n)))
      pin.generation root = some (pin,(HistoryChain.bases bs pin).reverse) :=
  HistoryTable.read_old (placedBytes (preserve w target (bytes.take n)))

-- A completed append advances the logical end by the encoded bytes.
-- Speculative writes may also be abandoned, without changing the root.
inductive Writes (pin : Node) : Arenas → Node → List Batch → Prop where
  | start (a : Arenas) (older : List Batch) (past : ∀ b ∈ older, b.base < pin.generation.val) :
      Writes pin a pin older
  | abandon {a prev bs} (prior : Writes pin a prev bs) (target : Nat) (suffix : Bytes) :
      Writes pin (extend a target suffix) prev bs
  | commit {a prev bs} (prior : Writes pin a prev bs) (root : Node) (b : Batch)
      (base : b.base = prev.generation.val) (link : ValidLink pin.generation root prev)
      (size : K) (crc : Std.U32)
      (endPos : root.address.val = (a root.arena.val ++ footer prev size crc).length) :
      Writes pin (extend a root.arena.val (footer prev size crc)) root (bs ++ [b])

theorem intact {a pin root bs} (steps : Writes pin a root bs) : Written a pin root bs := by
  induction steps with
  | start a older past => exact .start older past
  | abandon _ target suffix ih => exact preserve ih target suffix
  | @commit a prev bs _ r b base link size crc endPos ih =>
    apply Written.append (preserve ih r.arena.val (footer prev size crc))
      r b base link (a r.arena.val) [] size crc
    · simp [extend,footer]
    · simpa only [List.length_append,width] using endPos

open HistoryFeedback HistoryPlannedSweep

theorem afterWrites (old : Runtime) (valid : Valid old.schedule)
    (o : Observation) (go : enabled (planned old o))
    {a pin root bs log} (steps : Writes pin a root bs)
    (path : HistoryRounds.Timeline pin.generation log (HistoryBlocks.journal (bs.map build)))
    {probes pins low} (scan : HistoryPins.Scan probes pins low)
    (floor : pin.generation.val = HistoryPins.oldest low root.generation.val)
    (ps : List Nat) (perm : pins.Perm ps) :
    SweepSpec old o (HistoryWords.fetch HistoryTable.crc a) pin root bs log probes ps :=
  byteSweep old valid o go (intact steps) path scan floor ps perm

end PersistCollectionsProofKernel.HistoryArenaAppend
