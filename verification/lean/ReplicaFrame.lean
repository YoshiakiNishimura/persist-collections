import ReplicaReplayLoop

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaStorage
open Aeneas Aeneas.Std ReplicaVote Adaptive.TypedGraph
open scoped Classical
noncomputable section

def little (n : Nat) : Payload :=
  (List.range 8).map fun j => UInt8.ofNat (n / 256^j)

def tag (o : Word) (i : Nat) := little o.val ++ little i

theorem tagLength (o : Word) (i : Nat) : (tag o i).length = 16 := by
  simp [tag,little]

def unpack (x : UInt8) : Std.U8 := UScalar.ofNatCore x.toNat x.toNat_lt

theorem unpackRaw (b : Buffer) : (raw b.val).map unpack = b.val := by
  have one : ∀ x : Std.U8, unpack (UInt8.ofNat x.val) = x := by
    intro x
    apply UScalar.eq_of_val_eq
    simp [unpack,UScalar.ofNatCore_val_eq,
      Nat.mod_eq_of_lt (show x.val < 256 from x.hBounds)]
  simp [raw,List.map_map,Function.comp_def,one]

abbrev Checksum := Payload → UInt32

def decodeFrame (crc : Checksum) (o : Word) (i len : Nat) (sum : UInt32)
    (bytes : Payload) : Option Buffer :=
  let body := bytes.drop 16
  if h : bytes.take 16 = tag o i ∧ body.length = len ∧ crc body = sum ∧
      (body.map unpack).length ≤ Usize.max then
    some (Slice.from (body.map unpack) h.2.2.2)
  else none

theorem roundFrame (crc : Checksum) (o : Word) (i : Nat) (b : Buffer) :
    decodeFrame crc o i b.val.length (crc (raw b.val)) (tag o i ++ raw b.val) = some b := by
  have take : (tag o i ++ raw b.val).take 16 = tag o i := by
    rw [← tagLength o i]; simp
  have drop : (tag o i ++ raw b.val).drop 16 = raw b.val := by
    rw [← tagLength o i]; simp
  have len : (raw b.val).length = b.val.length := by simp [raw]
  have ok : b.val.length ≤ Usize.max := b.property
  simp [decodeFrame,take,drop,len,unpackRaw,ok]

theorem acceptedFrame (crc : Checksum) (o : Word) (i len : Nat) (sum : UInt32)
    (bytes : Payload) (b : Buffer) :
    decodeFrame crc o i len sum bytes = some b ↔
      bytes = tag o i ++ raw b.val ∧ len = b.val.length ∧ sum = crc (raw b.val) := by
  constructor
  · unfold decodeFrame
    dsimp only
    split
    next h =>
      intro eq
      obtain ⟨pre,size,hash,_⟩ := h
      have val := congrArg (fun s : Buffer => s.val) (Option.some.inj eq)
      have body : raw b.val = bytes.drop 16 := by
        rw [← val]
        simp [raw,List.map_map,Function.comp_def,unpack,UScalar.ofNatCore_val_eq]
      rw [body,← pre,List.take_append_drop]
      have l : (raw b.val).length = b.val.length := by simp [raw]
      rw [body] at l
      exact ⟨rfl,size.symm.trans l,hash.symm⟩
    · simp
  · rintro ⟨rfl,rfl,rfl⟩
    exact roundFrame _ _ _ _

def votedFrame (crc : Checksum) (o : Word) (i : Nat) (b : Buffer)
    (s : Slots) (five : Bool) : Frame :=
  ⟨s,five,decodeFrame crc o i b.val.length (crc (raw b.val))⟩

theorem storedFrame (crc : Checksum) (o : Word) (i : Nat) (b : Buffer)
    (s : Slots) (five : Bool)
    (size : s.val.length = (width five).val)
    (copies : (width five).val / 2 <
      (s.val.map value).count (some (tag o i ++ raw b.val))) :
    intact (votedFrame crc o i b s five) b := by
  have odd : (width five).val = 2 * ((width five).val / 2) + 1 := by cases five <;> rfl
  let g : Replication.Group Buffer b := {
    k := (width five).val / 2
    slots := s.val.map value
    envelope := tag o i ++ raw b.val
    decode := decodeFrame crc o i b.val.length (crc (raw b.val))
    width := by rw [List.length_map,size]; exact odd
    budget := by rw [List.length_map,size]; omega
    checked := roundFrame crc o i b }
  exact ⟨g,⟨s,five,rfl,odd⟩,rfl⟩

theorem selectionIff (crc : Checksum) (o : Word) (i len : Nat) (sum : UInt32)
    (s : Slots) (five : Bool) (b : Buffer) :
    selected ⟨s,five,decodeFrame crc o i len sum⟩ = some b ↔
    s.val.length = (width five).val ∧
    (width five).val / 2 < (s.val.map value).count (some (tag o i ++ raw b.val)) ∧
    len = b.val.length ∧ sum = crc (raw b.val) := by
  constructor
  · intro accepted
    have eq := (Classical.choose_spec (exactSelect s five)).2
    change (lookup s (Classical.choose (exactSelect s five))).bind
      (decodeFrame crc o i len sum) = some b at accepted
    rw [eq] at accepted
    by_cases size : s.val.length = (width five).val
    · by_cases low : ∀ x : Payload, (s.val.map value).count (some x) ≤ (width five).val / 2
      · rw [Replication.refuse low] at accepted
        contradiction
      push Not at low
      obtain ⟨x,hx⟩ := low
      have maj : (s.val.map value).length / 2 < (s.val.map value).count (some x) := by
        simpa [size] using hx
      have mem := List.count_pos_iff.mp (Nat.zero_lt_of_lt maj)
      rw [Replication.select,ite_eq_left (by simpa using size),
          Replication.wins _ x maj _ mem,Option.bind_some] at accepted
      obtain ⟨rfl,l,c⟩ := (acceptedFrame _ _ _ _ _ _ _).mp accepted
      exact ⟨size,hx,l,c⟩
    · simp [Replication.select,size] at accepted
  · rintro ⟨size,copies,rfl,rfl⟩
    exact selectedSpec _ _ (storedFrame crc o i b s five size copies)


structure Inputs where
  crc : Checksum
  five : Bool
  slots : Nat → Slots
  len : Nat → Nat
  sum : Nat → UInt32

def readFrame (a : Inputs) (i : Nat) (h : Header) :=
  selected ⟨a.slots i,a.five,decodeFrame a.crc h.origin i (a.len i) (a.sum i)⟩

theorem frameLoad (a : Inputs) (head : Word) (hs : List Header) (bs : List Buffer)
    (size : hs.length = bs.length)
    (each : ∀ i (hi : i < hs.length) (bi : i < bs.length),
      replica.valid_origin hs[i].origin head = Result.ok true ∧
      (a.slots i).val.length = (width a.five).val ∧
      (width a.five).val / 2 < ((a.slots i).val.map value).count
        (some (tag hs[i].origin i ++ raw bs[i].val)) ∧
      a.len i = bs[i].val.length ∧ a.sum i = a.crc (raw bs[i].val)) :
    loadAll (checkedRead head (readFrame a)) 0 hs = some bs := by
  apply fromEntries _ _ _ _ size
  intro i hi bi
  obtain ⟨valid,stored⟩ := each i hi bi
  simp only [Nat.zero_add,checkedRead,valid,ite_true,readFrame]
  exact (selectionIff _ _ _ _ _ _ _ _).mpr stored

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaStorage
