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

theorem paired (es : List Entry) (zs : List Segment) (len : es.length = zs.length) :
    (es.zip zs).map Prod.fst = es ∧ (es.zip zs).map Prod.snd = zs := by
  induction es generalizing zs with
  | nil => cases zs <;> simp_all
  | cons e es ih =>
    cases zs with
    | nil => simp at len
    | cons z zs =>
      obtain ⟨fst,snd⟩ := ih zs (by simpa using len)
      simp [fst,snd]

theorem selected (fetch : Entry → Option Bytes) (test : Segment → Bool)
    (es : List Entry) (zs : List Segment) (bs : List Bytes)
    (len : es.length = zs.length) (ok : es.mapM fetch = some bs) :
    (((es.zip zs).filter (fun p => test p.2)).map Prod.fst).mapM fetch =
      some (((bs.zip zs).filter (fun p => test p.2)).map Prod.fst) := by
  induction es generalizing zs bs with
  | nil => simp at ok; subst bs; simp
  | cons e es ih =>
    cases zs with
    | nil => simp at len
    | cons z zs =>
      cases h : fetch e with
      | none => simp [List.mapM_cons,h] at ok
      | some b =>
        cases t : es.mapM fetch with
        | none => simp [List.mapM_cons,h,t] at ok
        | some rest =>
          simp [List.mapM_cons,h,t] at ok
          subst bs
          have tail := ih zs rest (by simpa using len) t
          cases k : test z <;> simp [k,List.mapM_cons,h] at tail ⊢ <;> simp [tail]

open HistoryBuffers (emit pending)
open HistoryBuckets (Batch build)
open PersistCollections.BPlusTree.Cow.Sessions (Values)

theorem generated (codec : Codec) (c : HistoryRows.Codec) (s : Values) (b : Batch)
    (origin : ∀ k ∈ b.keys, ∃ e ∈ b.edits, e.1 = k)
    (fit : (emit (pending c s b) (build b).keys).flatten.length < 2^64)
    (test : Nat → Nat → Bool) (bridge : Bool) (empty : bridge = true → b.keys = []) :
    let bs := emit (pending c s b) (build b).keys
    let zs := HistoryBlocks.blocks (build b)
    let ps := (directory crc 0 bs).zip zs
    HistoryFiles.blocks (source codec b.base ps bs.flatten bridge) (fun z => test z.lo z.hi) b.base =
      some (((bs.zip zs).filter (fun p => test p.2.lo p.2.hi)).map Prod.fst) := by
  intro bs zs ps
  obtain ⟨count,pos,ord⟩ := HistoryBuffers.validated c s b origin fit
  have size (xs : List Bytes) (n : Nat) : (directory crc n xs).length = xs.length := by
    induction xs generalizing n <;> simp_all only [directory,List.length_cons,List.length_nil]
  have len : (directory crc 0 bs).length = zs.length := (size bs 0).trans count
  obtain ⟨fst,snd⟩ := paired _ _ len
  have skip : bridge = true → ps = [] := by
    intro yes
    have nil : bs = [] := by simp [bs,build,empty yes,emit]
    simp [ps,nil,directory]
  rw [read _ _ _ _ _ _ skip (by rw [fst]; exact pos) (by rw [snd]; exact ord)]
  apply selected _ (fun z => test z.lo z.hi) _ _ _ len
  simpa using HistorySidecar.layout crc [] bs (trailer codec b.base ps)

end PersistCollectionsProofKernel.HistoryWire
