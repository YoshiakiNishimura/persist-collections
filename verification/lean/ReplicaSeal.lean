import ReplicaName

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage ReplicaName ReplicaNamespace
open scoped Classical
noncomputable section

def digestBytes (x : Std.U32) : Payload :=
  (List.range 4).map fun j => UInt8.ofNat (x.val / 256^j)

theorem trailerSpec (x : Std.U32) :
    ∃ a, replica.trailer x = ok a ∧ raw (Array.to_slice a).val = digestBytes x := by
  simp [replica.trailer,-BitVec.ushiftRight_eq,lift,HShiftRight.hShiftRight,UScalar.shiftRight_IScalar,
    UScalar.shiftRight,IScalar.toNat,Array.to_slice,Array.make,raw,digestBytes,List.range_succ]
  have byte (n : Nat) : UInt8.ofNat (n % 256) = UInt8.ofNat n := by
    apply UInt8.toNat_inj.mp
    simp
  simp only [byte,UScalar.val,BitVec.ushiftRight_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,true_and]

abbrev Digest := Payload → Std.U32
def adapter : replica.Checksum Digest where
  digest f bytes := ok (f (raw bytes.val))

def sealedBytes (f : Digest) (p body : Payload) :=
  p ++ body ++ digestBytes (f (p ++ body))

theorem short (f : Digest) (bytes pre : Buffer) (h : bytes.val.length < 4) :
    replica.open_envelope adapter bytes pre f = ok none := by
  simp [replica.open_envelope,h]

def front (b : Buffer) (e : Size) : Buffer :=
  Slice.from (b.val.take e.val) (by simp)

theorem stepOpen (f : Digest) (bytes pre : Buffer)
    (e : Size) (sub : bytes.len - 4#usize = ok e) (bound : e.val + 4 = bytes.val.length)
    (a : Array Std.U8 4#usize)
    (tr : replica.trailer (f (raw (bytes.val.take e.val))) = ok a) :
    replica.open_envelope adapter bytes pre f =
      (do
        let rest ← replica.strip_frame (bytes.drop e) (Array.to_slice a) 0#usize
        if core.option.Option.is_none rest then ok none
        else if e < pre.len then ok none
        else
          let len ← e - pre.len
          replica.strip_frame (front bytes e) pre len) := by
  have ge : ¬bytes.len < 4#usize := not_lt.mpr (show 4 ≤ bytes.val.length by omega)
  have le : e.val ≤ bytes.val.length := by omega
  simp only [replica.open_envelope,ge,ite_false,sub,bind_ok]
  simp [core.slice.index.SliceIndexRangeToUsizeSlice.index,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index,le,adapter,tr,lift,front]

theorem sealSplit (f : Digest) (xs pre body : Payload) (e : Nat)
    (length : e + 4 = xs.length) :
    xs = sealedBytes f pre body ↔
      xs.drop e = digestBytes (f (xs.take e)) ∧ xs.take e = pre ++ body := by
  have len (x : Std.U32) : (digestBytes x).length = 4 := by simp [digestBytes]
  constructor
  · rintro rfl
    simp only [sealedBytes,List.length_append,len] at length
    have eq : e = (pre ++ body).length := by rw [List.length_append]; omega
    rw [sealedBytes,eq]
    simp only [List.take_left,List.drop_left,and_self]
  · rintro ⟨crc,content⟩
    rw [sealedBytes,← content,← crc,List.take_append_drop]

theorem trailerGate (s t : Buffer) (len : s.val.length = t.val.length) :
    ∃ out, replica.strip_frame s t 0#usize = ok out ∧
      (out = none ↔ raw s.val ≠ raw t.val) := by
  rw [stripSpec]
  simp [← len,rawInj]

theorem openIff (f : Digest) (bytes pre out : Buffer) :
    replica.open_envelope adapter bytes pre f = ok (some out) ↔
      raw bytes.val = sealedBytes f (raw pre.val) (raw out.val) := by
  by_cases small : bytes.val.length < 4
  · rw [short _ _ _ small]
    have no : raw bytes.val ≠ sealedBytes f (raw pre.val) (raw out.val) := by
      intro eq
      have len := congrArg List.length eq
      simp [sealedBytes,digestBytes,raw] at len
      omega
    simp [no]
  obtain ⟨e,sub,val⟩ := Planner.subS bytes.len 4#usize (by simpa using Nat.le_of_not_gt small)
  change e.val = bytes.val.length - 4 at val
  have bound : e.val + 4 = bytes.val.length := by omega
  obtain ⟨a,tr,enc⟩ := trailerSpec (f (raw (bytes.val.take e.val)))
  obtain ⟨opt,gate,test⟩ := trailerGate (bytes.drop e) (Array.to_slice a) (by
    simp [Array.to_slice]; omega)
  have length : e.val + 4 = (raw bytes.val).length := by simpa [raw] using bound
  rw [stepOpen f bytes pre e sub bound a tr,gate,bind_ok,sealSplit _ _ _ _ _ length]
  have drop : (raw bytes.val).drop e.val = raw (bytes.drop e).val := by simp [raw]
  have take : (raw bytes.val).take e.val = raw (bytes.val.take e.val) := by simp [raw]
  rw [drop,take,← enc]
  cases opt with
  | none =>
    have no := test.mp rfl
    simp only [no,false_and]
    simp [core.option.Option.is_none]
  | some z =>
    have yes := not_not.mp (mt test.mpr (by simp))
    simp only [core.option.Option.is_none,Option.isNone_some,Bool.false_eq_true,ite_false,yes,true_and]
    split
    next shortName =>
      have less : e.val < pre.val.length := shortName
      have no : raw (bytes.val.take e.val) ≠ raw pre.val ++ raw out.val := by
        intro eq
        have l := congrArg List.length eq
        simp [raw] at l
        omega
      simp [no]
    next longName =>
      obtain ⟨l,calcLen,vl⟩ := Planner.subS e pre.len (le_of_not_gt longName)
      have size : l.val = (front bytes e).val.length - pre.val.length := by
        simp [front] at *
        omega
      rw [calcLen,bind_ok,stripName _ _ _ _ size]
      simp [front]

theorem openTotal (f : Digest) (bytes pre : Buffer) :
    ∃ out, replica.open_envelope adapter bytes pre f = ok out := by
  by_cases small : bytes.val.length < 4
  · exact ⟨none,short _ _ _ small⟩
  obtain ⟨e,sub,val⟩ := Planner.subS bytes.len 4#usize (by simpa using Nat.le_of_not_gt small)
  change e.val = bytes.val.length - 4 at val
  obtain ⟨a,tr,_⟩ := trailerSpec (f (raw (bytes.val.take e.val)))
  rw [stepOpen f bytes pre e sub (by omega) a tr,stripSpec,bind_ok]
  by_cases lt : e < pre.len
  · simp [lt]
  obtain ⟨l,calcLen,_⟩ := Planner.subS e pre.len (le_of_not_gt lt)
  simp only [lt,ite_false,calcLen,bind_ok,stripSpec]
  split <;> exact ⟨_,rfl⟩

theorem sameContent (f : Digest) (p q x y : Payload) :
    sealedBytes f p x = sealedBytes f q y ↔ p ++ x = q ++ y := by
  have len (b : Payload) : (digestBytes (f b)).length = 4 := by simp [digestBytes]
  constructor
  · intro eq
    have size := congrArg List.length eq
    simp only [sealedBytes,List.length_append,len] at size
    have same : (p ++ x).length = (q ++ y).length := by simp; omega
    have strip (a b : Payload) : (sealedBytes f a b).take (a ++ b).length = a ++ b := by
      rw [sealedBytes,List.take_left]
    have cut := congrArg (List.take (p ++ x).length) eq
    rw [strip,same,strip] at cut
    exact cut
  · intro eq
    unfold sealedBytes
    rw [eq]

theorem openGeneration {n : Nat} {xs : List Gen} (live : Live n xs)
    (writer reader : Gen) (hw : writer ∈ xs) (hr : reader ∈ xs)
    (f : Digest) (body : Payload) (bytes pre out : Buffer)
    (written : raw bytes.val = sealedBytes f (name writer) body)
    (requested : raw pre.val = name reader) :
    replica.open_envelope adapter bytes pre f = ok (some out) ↔
      writer = reader ∧ body = raw out.val := by
  rw [openIff,written,requested,sameContent,liveSeparation live writer reader hw hr]

theorem opensSealed (f : Digest) (bytes pre : Buffer) (body : Payload)
    (written : raw bytes.val = sealedBytes f (raw pre.val) body) :
    ∃ out, replica.open_envelope adapter bytes pre f = ok (some out) ∧ raw out.val = body := by
  have size := congrArg List.length written
  simp [raw,sealedBytes,digestBytes] at size
  have fit : (body.map unpack).length ≤ Usize.max := by
    rw [List.length_map]
    exact Nat.le_trans (by omega : body.length ≤ bytes.val.length) bytes.property
  let out := Slice.from (body.map unpack) fit
  have val : raw out.val = body := by
    simp [out,raw,List.map_map,Function.comp_def,unpack,UScalar.ofNatCore_val_eq]
  exact ⟨out,(openIff _ _ _ _).mpr (by rw [val,written]),val⟩

/-- Compose both extracted quorums and the envelope reader. The returned
    slice is obtained from the winning slot, not supplied as a premise. -/
theorem votedEnvelope {n : Nat} {xs : List Gen} (live : Live n xs)
    (writer reader : Gen) (hw : writer ∈ xs) (hr : reader ∈ xs)
    (f : Digest) (body : Payload) (pre : Buffer) (requested : raw pre.val = name reader)
    (sizes : ReplicaSize.Slots) (slots : Slots) (rows : List ReplicaSize.Row)
    (len : Word) (expected : Size)
    (metadata : sizes.val = rows.map Prod.fst)
    (io : slots.val = rows.map (ReplicaSize.gated len))
    (configured : rows.length = (width reader.2.1).val)
    (size : len.val = expected.val)
    (length : (sealedBytes f (name writer) body).length = expected.val)
    (copies : (width reader.2.1).val / 2 <
      ((rows.map (ReplicaSize.gated len)).map value).count
        (some (sealedBytes f (name writer) body))) :
    let s := exactSlots expected slots
    replica.majority_size sizes reader.2.1 = ok (some len) ∧
    ∃ idx bytes, replica.majority s reader.2.1 = ok idx ∧ picked s idx = some bytes ∧
      (writer = reader → ∃ out, replica.open_envelope adapter bytes pre f = ok (some out) ∧ raw out.val = body) ∧
      ∀ out, replica.open_envelope adapter bytes pre f = ok (some out) ↔
        writer = reader ∧ body = raw out.val := by
  intro s
  obtain ⟨sizeRun,_,idx,vote,found⟩ := ReplicaSize.twoStage sizes slots rows _
    len expected _ metadata io configured size length copies
  rw [← pickedRaw] at found
  change (picked s idx).map _ = _ at found
  cases h : picked s idx with
  | none => simp [h] at found
  | some bytes =>
    rw [h,Option.map_some,Option.some.injEq] at found
    refine ⟨sizeRun,idx,bytes,vote,h,?_,fun out =>
      openGeneration live writer reader hw hr f body bytes pre out found requested⟩
    intro same
    exact opensSealed f bytes pre body (by rw [requested,← same]; exact found)

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
