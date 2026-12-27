import ReplicaHistory

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaStorage
open Aeneas Aeneas.Std Result ReplicaVote Adaptive.TypedGraph
open scoped Classical
noncomputable section

/-- Missing and failed bounded reads are None. Keep the slot position. -/
def exactItem (expected : Size) (x : Item) : Item :=
  x.bind fun v => if replica.final_len v.len expected = ok true then some v else none

def exactSlots (expected : Size) (s : Slots) : Slots :=
  Slice.from (s.val.map (exactItem expected)) (by simp)

theorem itemIff (expected : Size) (x : Item) (p : Payload) :
    value (exactItem expected x) = some p ↔
    value x = some p ∧ p.length = expected.val := by
  cases x with
  | none => simp [exactItem,value]
  | some v =>
    simp only [exactItem,Option.bind_some,finalLen]
    split
    next h =>
      simp [value]
      intro eq
      subst p
      simpa [raw] using h
    next h =>
      simp [value]
      intro eq
      subst p
      simpa [raw] using h

theorem exactCount (expected : Size) (xs : List Item) (p : Payload) :
    ((xs.map (exactItem expected)).map value).count (some p) =
      if p.length = expected.val then (xs.map value).count (some p) else 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.count_cons,ih,beq_iff_eq,itemIff]
    by_cases h : p.length = expected.val <;> simp [h]

theorem slotsVal (expected : Size) (s : Slots) :
    (exactSlots expected s).val = s.val.map (exactItem expected) := by simp [exactSlots]

theorem exactWinner (expected : Size) (s : Slots) (five : Bool) (p : Payload)
    (size : s.val.length = (width five).val)
    (length : p.length = expected.val)
    (copies : (width five).val / 2 < (s.val.map value).count (some p)) :
    ∃ idx, replica.majority (exactSlots expected s) five = ok idx ∧
      lookup (exactSlots expected s) idx = some p := by
  obtain ⟨idx,run,eq⟩ := exactSelect (exactSlots expected s) five
  refine ⟨idx,run,eq.trans ?_⟩
  have widthEq : ((exactSlots expected s).val.map value).length = (width five).val := by
    simp [exactSlots,size]
  have majority : ((exactSlots expected s).val.map value).length / 2 <
      ((exactSlots expected s).val.map value).count (some p) := by
    rw [widthEq]
    rw [slotsVal]
    rw [exactCount,ite_eq_left length]
    exact copies
  rw [Replication.select,ite_eq_left widthEq]
  exact Replication.wins _ _ majority _ (List.count_pos_iff.mp (Nat.zero_lt_of_lt majority))

theorem exactTagged (expected : Size) (s : Slots) (five : Bool) (o : Word)
    (i len : Size) (crc : Checksum) (sum : UInt32) (b : Buffer) :
    taggedRead (exactSlots expected s) five o i len crc sum = ok (some b) ↔
    taggedRead s five o i len crc sum = ok (some b) ∧ expected.val = b.val.length + 16 := by
  rw [taggedReadIff,taggedReadIff]
  have cnt := exactCount expected s.val (tag o i.val ++ raw b.val)
  have length : (tag o i.val ++ raw b.val).length = b.val.length + 16 := by
    simp [raw,tagLength,Nat.add_comm]
  rw [length] at cnt
  simp only [slotsVal,List.length_map,cnt]
  by_cases h : b.val.length + 16 = expected.val
  · rw [ite_eq_left h]; simp [h]
  · rw [ite_eq_right h]; simp [Ne.symm h]

/-- With the actual frame length gate the additional filtering is transparent
    for successful tagged reads, including the reverse implication. -/
theorem filteredFrame (expected : Size) (s : Slots) (five : Bool) (o : Word)
    (i len : Size) (crc : Checksum) (sum : UInt32) (b : Buffer)
    (gate : replica.frame_len len = ok (some expected)) :
    taggedRead (exactSlots expected s) five o i len crc sum = ok (some b) ↔
    taggedRead s five o i len crc sum = ok (some b) := by
  rw [exactTagged]
  refine ⟨And.left,fun run => ⟨run,?_⟩⟩
  have length := ((taggedReadIff _ _ _ _ _ _ _ _).mp run).2.2.1
  rw [((frameSize len).2 expected).mp gate,length]

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaStorage
