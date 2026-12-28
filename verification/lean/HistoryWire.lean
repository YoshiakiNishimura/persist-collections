import HistoryBuffers

namespace PersistCollectionsProofKernel.HistoryWire
open PersistCollections.BPlusTree.Cow.Sessions.MVCC
open HistoryFooter (Bytes)
open HistorySidecar (Entry directory)
open HistoryDirectory (fences offsets)
open HistoryTable (crc)

-- Natural numbers model the decoded fields. The Rust codec checks widths.
structure Block where
  lo : Nat
  hi : Nat
  offset : Nat
  len : Nat
  crc : HistoryWords.Small

def strip (p : Entry × Segment) : Block :=
  ⟨p.2.lo,p.2.hi,p.1.offset,p.1.len,p.1.crc⟩

def inflate (g : Nat) (b : Block) : Entry × Segment :=
  (⟨b.offset,b.len,b.crc⟩,
    { base := g, lo := b.lo, hi := b.hi, rows := [], covers := by simp })

abbrev Index := Nat × List Block

structure Codec where
  encode : Index → Bytes
  decode : Bytes → Option Index
  inverse : ∀ i, decode (encode i) = some i

def decode (c : Codec) (bs : Bytes) :=
  (c.decode bs).map fun p => (p.1,p.2.map (inflate p.1))

def restore (g : Nat) (ps : List (Entry × Segment)) := (ps.map strip).map (inflate g)

theorem erased (g : Nat) (ps : List (Entry × Segment)) (test : Nat → Nat → Bool)
    (prev : Option Nat) :
    let recovered := restore g ps
    recovered.isEmpty = ps.isEmpty ∧ recovered.map Prod.fst = ps.map Prod.fst ∧
    fences prev (recovered.map Prod.snd) = fences prev (ps.map Prod.snd) ∧
    (recovered.filter (fun p => test p.2.lo p.2.hi)).map Prod.fst =
      (ps.filter (fun p => test p.2.lo p.2.hi)).map Prod.fst := by
  induction ps generalizing prev with
  | nil => simp [restore]
  | cons p ps ih =>
    obtain ⟨_,first,ordered,chosen⟩ := ih (some p.2.hi)
    simp only [restore,List.map_cons,List.map_map] at *
    cases eq : test p.2.lo p.2.hi <;>
      simp [inflate,strip,fences,eq,ordered,chosen]

def trailer (c : Codec) (g : Nat) (ps : List (Entry × Segment)) :=
  c.encode (g,ps.map strip)

def source (c : Codec) (g : Nat) (ps : List (Entry × Segment)) (data : Bytes)
    (bridge : Bool) : HistoryFiles.Source where
  lookup n := if n = g then
    let idx := trailer c g ps
    some ⟨data ++ idx,idx.length,crc idx⟩ else none
  decode := decode c
  bridge _ := bridge

theorem read (c : Codec) (g : Nat) (ps : List (Entry × Segment)) (data : Bytes)
    (bridge : Bool) (test : Nat → Nat → Bool)
    (empty : bridge = true → ps = [])
    (pos : offsets data.length 0 (ps.map Prod.fst) = true)
    (ord : fences none (ps.map Prod.snd) = true) :
    HistoryFiles.blocks (source c g ps data bridge) (fun z => test z.lo z.hi) g =
      ((ps.filter (fun p => test p.2.lo p.2.hi)).map Prod.fst).mapM
        (HistorySidecar.read crc (data ++ trailer c g ps) data.length) := by
  obtain ⟨same,first,ordered,chosen⟩ := erased g ps test none
  have back : decode c (trailer c g ps) = some (g,restore g ps) := by
    simp [decode,trailer,c.inverse,restore]
  have skip : ¬(bridge = true ∧ ¬restore g ps = []) := by
    rintro ⟨yes,no⟩
    exact no (by simp [restore,empty yes])
  simp [HistoryFiles.blocks,source,back,first,ordered,chosen,pos,ord,skip]
  rw [HistoryCursor.equivalent _ _ _ _ (by simp [HistoryCursor.Valid]),List.mapM_map]

end PersistCollectionsProofKernel.HistoryWire
