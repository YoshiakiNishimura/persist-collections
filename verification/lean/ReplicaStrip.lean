import ReplicaFrame

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaStorage
open Aeneas Aeneas.Std Result ReplicaAdapter ReplicaVote
open scoped Classical
noncomputable section

theorem fullPrefix (a b : Bytes) :
    common a b = a.length ↔ b.take a.length = a := by
  constructor
  · intro h
    have eq := (prefixLaw a b).2.2
    rw [h,List.take_length] at eq
    exact eq.symm
  · intro h
    have append : ∀ x y : Bytes, common x (x ++ y) = x.length := by
      intro x y
      induction x <;> simp_all [common,comparisons]
    have eq := List.take_append_drop a.length b
    rw [h] at eq
    rw [← eq]
    exact append _ _

theorem stripSpec (bytes pre : Buffer) (len : Size) :
    replica.strip_frame bytes pre len =
      ok (if bytes.val.take pre.val.length = pre.val ∧
             (bytes.val.drop pre.val.length).length = len.val then
            some (bytes.drop pre.len) else none) := by
  obtain ⟨k,eq,h⟩ := matched pre.val bytes.val 0#usize (by simpa using pre.len.hBounds)
  have val : k.val = common pre.val bytes.val := by simpa using h
  have run : replica.matched pairs ⟨pre,bytes,false⟩ = ok k :=
    (pairMatch pre bytes false).trans eq
  have le := (prefixLaw pre.val bytes.val).2.1
  rw [← val] at le
  have iffTag : k.val = pre.val.length ↔ bytes.val.take pre.val.length = pre.val := by
    rw [val,fullPrefix]
  simp only [replica.strip_frame,run,bind_ok]
  by_cases same : k.val = pre.val.length
  · have e : k = pre.len := UScalar.eq_of_val_eq same
    subst k
    change pre.val.length ≤ bytes.val.length at le
    simp [core.slice.index.SliceIndexRangeFromUsizeSlice.index,le,iffTag.mp same]
    split <;> rfl
  · simp [same,mt iffTag.mpr same]

def verifyBody (crc : Checksum) (sum : UInt32) (b : Buffer) : Option Buffer :=
  if crc (raw b.val) = sum then some b else none

theorem checkedStrip (crc : Checksum) (sum : UInt32) (bytes pre : Buffer)
    (o : Word) (i : Nat) (len : Size) (encoded : raw pre.val = tag o i) :
    (do
      let body ← replica.strip_frame bytes pre len
      ok (body.bind (verifyBody crc sum))) =
    ok (decodeFrame crc o i len.val sum (raw bytes.val)) := by
  have n : pre.val.length = 16 := by
    have eq := congrArg List.length encoded
    simpa [raw,tagLength] using eq
  have prefixEq : (raw bytes.val).take 16 = tag o i ↔ bytes.val.take 16 = pre.val := by
    rw [← encoded,← rawInj]
    simp [raw]
  have bodyEq : (raw bytes.val).drop 16 = raw (bytes.drop pre.len).val := by
    simp [raw,n]
  have fit : (bytes.drop pre.len).val.length ≤ Usize.max := (bytes.drop pre.len).property
  have length : (raw (bytes.drop pre.len).val).length = (bytes.val.drop 16).length := by
    simp [raw,n]
  rw [stripSpec,bind_ok]
  simp only [decodeFrame,bodyEq,prefixEq,length,unpackRaw,fit,n]
  split <;> simp_all [verifyBody]; split <;> simp_all
  ext
  simp [n]

/-- When voting returned a byte slice, the Rust gate followed by the
    checksum test accepts exactly the majority-backed tagged payload. -/
theorem votedStrip (crc : Checksum) (sum : UInt32) (bytes pre : Buffer)
    (o : Word) (i : Nat) (len : Size) (encoded : raw pre.val = tag o i)
    (s : Slots) (five : Bool) (b : Buffer)
    (winner : lookup s (Classical.choose (exactSelect s five)) = some (raw bytes.val)) :
    (do
      let body ← replica.strip_frame bytes pre len
      ok (body.bind (verifyBody crc sum))) = ok (some b) ↔
    s.val.length = (width five).val ∧
    (width five).val / 2 < (s.val.map value).count (some (tag o i ++ raw b.val)) ∧
    len.val = b.val.length ∧ sum = crc (raw b.val) := by
  rw [checkedStrip crc sum bytes pre o i len encoded, Result.ok.injEq,
      ← selectionIff crc o i len.val sum s five b]
  simp [selected,winner]

def picked (s : Slots) (idx : Option Size) : Option Buffer :=
  idx.bind fun k => (s.val[k.val]?).bind fun x => x.map alloc.vec.Vec.deref

theorem pickedRaw (s : Slots) (idx : Option Size) :
    (picked s idx).map (fun b => raw b.val) = lookup s idx := by
  cases idx with
  | none => rfl
  | some k =>
    cases h : s.val[k.val]? with
    | none => simp [picked,lookup,h]
    | some x => cases x <;> simp [picked,lookup,h,value,alloc.vec.Vec.deref]

def readSlots (s : Slots) (five : Bool) (pre : Buffer) (len : Size)
    (crc : Checksum) (sum : UInt32) : Result (Option Buffer) := do
  let idx ← replica.majority s five
  match picked s idx with
  | none => ok none
  | some bytes =>
    let body ← replica.strip_frame bytes pre len
    ok (body.bind (verifyBody crc sum))

theorem readSlotsSpec (s : Slots) (five : Bool) (pre : Buffer) (len : Size)
    (crc : Checksum) (sum : UInt32) (o : Word) (i : Nat)
    (encoded : raw pre.val = tag o i) :
    readSlots s five pre len crc sum =
      ok (selected ⟨s,five,decodeFrame crc o i len.val sum⟩) := by
  let idx := Classical.choose (exactSelect s five)
  have run : replica.majority s five = ok idx := (Classical.choose_spec (exactSelect s five)).1
  unfold readSlots
  rw [run,bind_ok]
  change _ = ok ((lookup s idx).bind (decodeFrame crc o i len.val sum))
  rw [← pickedRaw]
  cases picked s idx with
  | none => rfl
  | some bytes => exact checkedStrip crc sum bytes pre o i len encoded

theorem littleInj (a b : Nat) (ha : a < 2^64) (hb : b < 2^64)
    (eq : little a = little b) : a = b := by
  have digits := congrArg (List.map UInt8.toNat) eq
  simp [little,List.range_succ] at digits
  omega

theorem tagInj (o p : Word) (i j : Nat) (hi : i < 2^64) (hj : j < 2^64)
    (eq : tag o i = tag p j) : o = p ∧ i = j := by
  have first := congrArg (List.take 8) eq
  have second := congrArg (List.drop 8) eq
  have len : ∀ n, (little n).length = 8 := by simp [little]
  have take : ∀ a b, (tag a b).take 8 = little a.val := by
    intro a b
    unfold tag
    rw [← len a.val]; simp
  have drop : ∀ a b, (tag a b).drop 8 = little b := by
    intro a b
    unfold tag
    rw [← len a.val]; simp
  rw [take,take] at first
  rw [drop,drop] at second
  exact ⟨UScalar.eq_of_val_eq (littleInj _ _ o.hBounds p.hBounds first), littleInj _ _ hi hj second⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaStorage
