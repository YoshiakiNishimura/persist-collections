import HistoryRows

namespace PersistCollectionsProofKernel.HistorySidecar
open HistoryFooter (Bytes slice)
open HistoryWords (Small)
open HistoryRows (Codec Row write Fits readBatch)

structure Entry where
  offset : Nat
  len : Nat
  crc : Small

abbrev Checksum := Bytes → Small

def directory (crc : Checksum) (atByte : Nat) : List Bytes → List Entry
  | [] => []
  | b::bs => ⟨atByte,b.length,crc b⟩ :: directory crc (atByte+b.length) bs

def read (crc : Checksum) (file : Bytes) (indexAt : Nat) (e : Entry) : Option Bytes :=
  let bs := slice file e.offset e.len
  if e.offset + e.len ≤ indexAt ∧ bs.length = e.len ∧ crc bs = e.crc then
    some bs else none

theorem layout (crc : Checksum) (pre : Bytes) (bs : List Bytes) (index : Bytes) :
    (directory crc pre.length bs).mapM
      (read crc (pre ++ bs.flatten ++ index) (pre.length + bs.flatten.length)) =
      some bs := by
  induction bs generalizing pre with
  | nil => rfl
  | cons b bs ih =>
    have head : read crc (pre ++ (b::bs).flatten ++ index)
        (pre.length + (b::bs).flatten.length) ⟨pre.length,b.length,crc b⟩ = some b := by
      simp [read,slice,List.append_assoc]
    rw [directory,List.mapM_cons,head]
    have tail := ih (pre ++ b)
    simp only [List.length_append,List.append_assoc,Nat.add_assoc] at tail
    simp only [List.flatten_cons,List.length_append,List.append_assoc,tail]; rfl

structure Index where
  encode : List Entry → Bytes
  decode : Bytes → Option (List Entry)
  inverse : ∀ es, decode (encode es) = some es

def load (crc : Checksum) (idx : Index) (file : Bytes) (len : Nat) (expected : Small) :
    Option (List Bytes) := do
  if len > file.length then none else
    let off := file.length - len
    let bytes := file.drop off
    if crc bytes ≠ expected then none else
      let es ← idx.decode bytes
      es.mapM (read crc file off)

def trailer (crc : Checksum) (idx : Index) (bs : List Bytes) :=
  idx.encode (directory crc 0 bs)

theorem roundtrip (crc : Checksum) (idx : Index) (bs : List Bytes) :
    let index := trailer crc idx bs
    load crc idx (bs.flatten ++ index) index.length (crc index) = some bs := by
  intro index
  have size : index.length ≤ (bs.flatten ++ index).length := by simp
  have cut : (bs.flatten ++ index).length - index.length = bs.flatten.length := by simp
  have dec : idx.decode index = some (directory crc 0 bs) := idx.inverse _
  have all := layout crc [] bs index
  simp only [List.length_nil,List.nil_append,Nat.zero_add] at all
  simp only [load,ite_eq_right (Nat.not_lt.mpr size),cut,List.drop_left,ne_eq,
    not_true_eq_false,↓reduceIte,dec,Option.bind_eq_bind,Option.bind_some,all]

theorem decode (crc : Checksum) (idx : Index) (c : Codec) (limit : Nat)
    (blocks : List (List Row)) (fit : ∀ rs ∈ blocks, Fits c limit rs) :
    let bs := blocks.map (write c)
    let index := trailer crc idx bs
    (load crc idx (bs.flatten ++ index) index.length (crc index)).bind (readBatch c limit) =
      some blocks.flatten := by
  intro bs index
  rw [roundtrip crc idx bs]
  exact HistoryRows.batch c limit blocks fit

def selected (keep : Entry → Bool) : List Entry → List Bytes → List Bytes
  | e::es,b::bs => if keep e then b :: selected keep es bs else selected keep es bs
  | _,_ => []

theorem selection (keep : Entry → Bool) (fetch : Entry → Option Bytes)
    (es : List Entry) (bs : List Bytes) (ok : es.mapM fetch = some bs) :
    (es.filter keep).mapM fetch = some (selected keep es bs) := by
  induction es generalizing bs with
  | nil => simp [selected]
  | cons e es ih =>
    cases h : fetch e with
    | none => simp [List.mapM_cons,h] at ok
    | some b =>
      cases t : es.mapM fetch with
      | none => simp [List.mapM_cons,h,t] at ok
      | some rest =>
        simp [List.mapM_cons,h,t] at ok
        subst bs
        cases k : keep e <;> simp [selected,k,List.mapM_cons,h,ih rest t]

theorem indexed (keep : Entry → Bool) (crc : Checksum) (idx : Index) (bs : List Bytes) :
    let es := directory crc 0 bs
    (es.filter keep).mapM (read crc (bs.flatten ++ idx.encode es) bs.flatten.length) =
      some (selected keep es bs) := by
  intro es
  apply selection
  simpa only [List.length_nil,List.nil_append,Nat.zero_add] using layout crc [] bs (idx.encode es)

end PersistCollectionsProofKernel.HistorySidecar
