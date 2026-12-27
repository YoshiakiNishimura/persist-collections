import ReplicaSlotLoop

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage ReplicaName ReplicaNamespace
open scoped Classical
noncomputable section
open ByteWrite (Events)
open ReplicaAdapter ReplicaPipeline
open Adaptive.TypedGraph
open ReplicationUnits (Data Edit Votes)
open ReplicationUnits (literal header)
open Adaptive.TypedGraph.ReplicationUnits (pages)

structure Storage where
  five : Bool
  crc : Checksum
  attempts : Nat → Nat → FileAttempt
  observed : Nat → Slots

def asBlock (x : Payload) (small : x.length ≤ vecLimit) : Buffer :=
  Slice.from (x.map unpack) (by rw [List.length_map]; exact small.trans (Nat.div_le_self _ _))

theorem asBlockRaw (x : Payload) (h : x.length ≤ vecLimit) :
    raw (asBlock x h).val = x := by
  simp [asBlock,raw,List.map_map,Function.comp_def,unpack,UScalar.ofNatCore_val_eq]

def asFrame (o : Word) (i : Size) (x : Payload) (h : x.length ≤ vecLimit) :=
  buildFrame o i (asBlock x h) (by simpa [asBlock] using h)

/-- Success is determined by the extracted loop, independently of future damage.
    The recorded slots are ghost data from a later restart. -/
def writeRecord (d : Storage) : WritePage := fun n o x =>
  if hn : n < 2^UScalarTy.Usize.numBits then
    if hx : x.length ≤ vecLimit then
      let i : Size := UScalar.ofNatCore n hn
      let frame := asFrame o i x hx
      if replica.emit_slots (unitSink (d.attempts n) frame) () d.five = ok (.Ok (),()) then
        some (record o i (asBlock x hx) d.crc (d.observed n))
      else none
    else none
  else none

def Survives (d : Storage) (n : Nat) (o : Word) (x : Payload) : Prop :=
  (d.observed n).val.length = (width d.five).val ∧
  ∀ (i : Size), i.val = n → ∀ hx : x.length ≤ vecLimit,
    2 * damaged (asFrame o i x hx) (d.observed n).val < (width d.five).val

def restrictedWrite (d : Storage) : WritePage := fun n o x =>
  if Survives d n o x then writeRecord d n o x else none

theorem localContract (d : Storage) : SlotContract d.five d.crc (restrictedWrite d) := by
  intro n o x r run
  unfold restrictedWrite at run
  split at run
  next survive =>
    unfold writeRecord at run
    split at run
    next hn =>
      split at run
      next hx =>
        simp only at run
        split at run
        next success =>
          let i : Size := UScalar.ofNatCore n hn
          have bound : (asBlock x hx).val.length ≤ vecLimit := by simpa [asBlock] using hx
          have output := emittedSlots (d.attempts n) (asFrame o i x hx) d.five
            (d.observed n).val survive.1 success
          refine ⟨i,asBlock x hx,d.observed n,_,_,bound,rfl,asBlockRaw _ _,(Option.some.inj run).symm,
            by simp,output,?_⟩
          simpa using survive.2 i rfl hx
        next => contradiction
      next => contradiction
    next => contradiction
  next => contradiction

def SurvivingPages (d : Storage) (head : Word) (old : List Edit) (os : List Word)
    (n : Nat) (xs : List Payload) : Prop :=
  ∀ j x, xs[j]? = some x →
    Survives d (n+j) (choiceAt head old os (n+j) x) x

theorem sameCalls (d : Storage) (head : Word) (old : List Edit) (os : List Word)
    (xs : List Payload) (seen : List Part)
    (live : SurvivingPages d head old os seen.length xs) :
    callbacks (staging head old os (restrictedWrite d)) seen xs =
      callbacks (staging head old os (writeRecord d)) seen xs := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    have first := live 0 x rfl
    simp only [Nat.add_zero] at first
    rw [callbacks,callbacks]
    have same : staging head old os (restrictedWrite d) seen x =
        staging head old os (writeRecord d) seen x := by
      simp only [staging,restrictedWrite,ite_eq_left first]
    rw [same]
    unfold staging
    cases w : writeRecord d seen.length (choiceAt head old os seen.length x) x with
    | none => rfl
    | some r =>
      apply ih (seen ++ [r])
      intro j y atIndex
      have tail := live (j+1) y (by simpa using atIndex)
      simpa only [List.length_append,List.length_cons,List.length_nil,zero_add,Nat.add_assoc,
        Nat.add_comm 1 j] using tail

theorem recoveredPages {head old os} (prev : Previous head old os)
    (d : Storage) (b : Buf) (rs : List Part)
    (success : replica.emit_pages (pageSink (staging head old os (writeRecord d))) [] b =
      ok (.Ok (),rs))
    (live : SurvivingPages d head old os 0 (pages (raw b.val))) :
    PageWriter head (raw b.val) (rs.map Part.origin) ∧
    Files d.five d.crc 0 rs (pageEntries (raw b.val)) ∧
    readParts head d.five d.crc rs = ok (some (pages (raw b.val))) ∧
    ∃ blocks, readParts head d.five d.crc rs = ok (some blocks) ∧
      blocks.flatten = raw b.val ∧
      ∀ image : Buffer, raw image.val = blocks.flatten →
        finalCheck d.crc image b.len (d.crc (raw b.val)) = ok true := by
  rw [emitPages,← sameCalls d head old os _ [] live,← emitPages] at success
  obtain ⟨written,files,read⟩ := stagedPages prev (localContract d) b rs success
  exact ⟨written,files,read,(pageRead b written files).2.2.2⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
