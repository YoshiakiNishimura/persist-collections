import ReplicaReceiptCodec
namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage
open Adaptive.TypedGraph
open ReplicationUnits (Edit Data literal header)
open Planner.Folding (source)
open scoped Classical
noncomputable section
open Adaptive.TypedGraph.AdaptiveReplication
open PersistCollections RepeatedRecoveryCTL RecoveryCTL.Mode
open MigrationCTL (Side engine)
open Replication (chosen bundle)
open ReplicaName ReplicaNamespace ReplicaAdapter ReplicaPipeline

open ReplicaDecimal
namespace HeldRoot

namespace Reopened
variable {diff : Bool}

namespace ReceiptWire

-- Each boundary is a restart point. No later attempt reuses a stranded slot.
inductive FileRun (s : Damaged diff) : Damaged diff → List PublicStep → Bytes → Prop where
  | start : FileRun s s [] (encode [])
  | reserveCut {t log disk slots es c okSave after} :
      FileRun s t log disk → codec.decode disk = some slots →
      durableCut codec slots (slots ++ [none]) es c = ok (okSave,some after) →
      FileRun s t log after
  | attempt {t u log disk slots es c reserved p x fs d okSave after} :
      FileRun s t log disk → codec.decode disk = some slots →
      durableCut codec slots (slots ++ [none]) es c = ok (true,some reserved) →
      UnifiedRun t [p] [x] [] u →
      durableCut codec (slots ++ [none]) (slots ++ [receiptInput x.reply]) fs d =
        ok (okSave,some after) →
      FileRun s u (log ++ [x]) after
  | fault {t u log disk p xs} : FileRun s t log disk →
      UnifiedRun t [p] [] [xs] u → FileRun s u log disk

theorem recoverFile {s t : Damaged diff} {log disk} (run : FileRun s t log disk) :
    ∃ slots, codec.decode disk = some slots ∧ JointRun s t log slots .idle := by
  induction run with
  | start =>
    refine ⟨[],?_,.start⟩
    exact (canonical _ _ _).mpr ⟨rfl,by simp⟩
  | @reserveCut t log disk slots es c okSave after _ read saved ih =>
    obtain ⟨prior,eq,joint⟩ := ih
    rw [read] at eq
    cases Option.some.inj eq
    obtain ⟨_,_,recovered,spec,decoded,valid,_⟩ := Reopened.reserveCut joint codec es c
    rw [saved] at spec
    simp at spec
    obtain ⟨rfl,rfl⟩ := spec
    exact ⟨_,decoded,valid⟩
  | @attempt t u log disk slots es c reserved p x fs d okSave after _ read saved step finish ih =>
    obtain ⟨prior,eq,joint⟩ := ih
    rw [read] at eq
    cases Option.some.inj eq
    obtain ⟨_,pending⟩ := confirmedAttempt joint step saved
    obtain ⟨_,_,recovered,spec,decoded,valid,_⟩ := finishCut pending codec fs d
    rw [finish] at spec
    simp at spec
    obtain ⟨rfl,rfl⟩ := spec
    exact ⟨_,decoded,valid⟩
  | fault _ step ih =>
    obtain ⟨_,eq,joint⟩ := ih
    exact ⟨_,eq,.fault joint step⟩

theorem fileCTL {s t : Damaged diff} {log disk} (run : FileRun s t log disk)
    (start : Word) (exactStart : start.val = s.recovered.round.head.val) :
    ∃ slots, codec.decode disk = some slots ∧
    0 < start.val ∧ ∃ final, checkedReplay (start,start) slots = ok (some final) ∧
      final.1.val ≤ t.recovered.round.head.val ∧ t.recovered.round.head.val ≤ final.2.val ∧
      AG (machine diff) (point t.recovered) (guarantee (machine diff) (version s.recovered)) ∧
      ∀ front, ((¬ ∃ x ∈ front, pullFault x) → ∃ rest, PartialListing t.recovered front rest) →
      ∀ images other, exactRead final.2 front (atHead t.recovered images other) =
        if (¬ ∃ x ∈ front, pullFault x) ∧ observedDir front (roundGen diff t.recovered.round) ∧
          final.2.val = t.recovered.round.head.val then
          ok ([roundGen diff t.recovered.round],some (raw (log.foldl advanceRead (readState s)).2.val))
        else ok ([],none) := by
  obtain ⟨slots,read,joint⟩ := recoverFile run
  exact ⟨slots,read,jointCTL joint start exactStart⟩

def completeCut : SaveCut := ⟨true,true,true,true,false,none⟩

theorem drainAll (bs : List Buffer) (prior : Bytes) :
    ByteWrite.drain true (bs.flatMap fullEvents) prior bs =
      ok (true,[],prior ++ ByteWrite.payload bs) := by
  induction bs generalizing prior with
  | nil => simp [ByteWrite.drain,ByteWrite.payload]
  | cons b bs ih =>
    simp [ByteWrite.drain,writing.complete,fullTransfer b _ _,ih,ByteWrite.payload]

theorem persistAll (old next : List (Option Word)) :
    durableCut codec old next ((codec.encode next).flatMap fullEvents) completeCut =
      ok (true,some (encode next)) := by
  simp [durableCut,saveReceipt,completeCut,drainAll,confirmed,receiptCut,codec,serialized]

theorem replayDisk {s t u : Damaged diff} {ps log bs prior slots}
    (disk : UnifiedRun t ps log bs u) (pre : FileRun s t prior (encode slots)) :
    FileRun s u (prior ++ log) (encode (slots ++ (log.map PublicStep.reply).map receiptInput)) := by
  induction disk generalizing prior slots with
  | nil => simpa using pre
  | @write s u v p ps a e log bs cmd step _ ih =>
    have one : UnifiedRun s [p] [⟨e,u.recovered.round.head.val,some a.request.bytes⟩] [] u :=
      .write cmd step .nil
    have read : codec.decode (encode slots) = some slots := by
      simpa [codec,serialized] using codec.roundtrip slots
    simpa using ih (.attempt pre read (persistAll _ _) one (persistAll _ _))
  | @repair s u v p ps a e log bs cmd step _ ih =>
    have one : UnifiedRun s [p] [⟨e,u.recovered.round.head.val,none⟩] [] u :=
      .repair cmd step .nil
    have read : codec.decode (encode slots) = some slots := by
      simpa [codec,serialized] using codec.roundtrip slots
    simpa using ih (.attempt pre read (persistAll _ _) one (persistAll _ _))
  | @fault s v p ps xs bound log bs cmd _ ih =>
    have one : UnifiedRun s [p] [] [xs] (moreDamage s xs bound) := .fault cmd .nil
    exact ih (.fault pre one)


-- None rejects before evaluating the store continuation.
def withDecoded {α : Type} (fuel : Nat) (disk : Bytes)
    (access : List (Option Word) → α) : Option α :=
  (decode fuel disk).map access

theorem rejectPrefix {α : Type} (fuel : Nat) (xs : List (Option Word)) (n : Nat)
    (short : n < (encode xs).length) (access : List (Option Word) → α) :
    withDecoded fuel ((encode xs).take n) access = none := by
  rw [withDecoded,truncated _ _ _ short]; rfl

theorem boundedRead {α : Type} (fuel : Nat) (disk : Bytes)
    (xs : List (Option Word)) (read : codec.decode disk = some xs)
    (access : List (Option Word) → α) :
    withDecoded fuel disk access = if xs.length ≤ fuel then some (access xs) else none := by
  have encoded := ((canonical _ _ _).mp read).1
  unfold withDecoded
  split
  · rename_i fits
    rw [(canonical _ _ _).mpr ⟨encoded,fits⟩]; rfl
  · rename_i over
    cases result : decode fuel disk with
    | none => rfl
    | some ys =>
      obtain ⟨same,le⟩ := (canonical _ _ _).mp result
      have unique : codec.decode disk = some ys := by
        rw [← same]
        simpa [codec,serialized] using codec.roundtrip ys
      rw [read] at unique
      cases Option.some.inj unique
      contradiction

theorem boundedReplay {s t : Damaged diff} {log disk} (run : FileRun s t log disk)
    (start : Word) (exactStart : start.val = s.recovered.round.head.val) (fuel : Nat) :
    ∃ slots final, codec.decode disk = some slots ∧
      withDecoded fuel disk (checkedReplay (start,start)) =
        (if slots.length ≤ fuel then some (ok (some final)) else none) ∧
      final.1.val ≤ t.recovered.round.head.val ∧ t.recovered.round.head.val ≤ final.2.val ∧
      AG (machine diff) (point t.recovered) (guarantee (machine diff) (version s.recovered)) := by
  obtain ⟨slots,read,_,final,replay,lo,hi,ctl,_⟩ := fileCTL run start exactStart
  refine ⟨slots,final,read,?_,lo,hi,ctl⟩
  rw [boundedRead _ _ _ read,replay]

end ReceiptWire
end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
