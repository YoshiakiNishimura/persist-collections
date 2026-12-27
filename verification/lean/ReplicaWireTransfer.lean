import ReplicaWireEncoder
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
open Planner (limit bound)

theorem transfer {s t : Damaged diff} {log} {disk : Input} (run : FileRun s t log disk.val)
    (old : Bytes) (events : ByteWrite.Events) (c : SaveCut)
    (fuel : Std.Usize) {E : Type} (reserve : Reservations E) :
    ∃ slots out written rest, ∃ part : Input,
      replica.encode_receipts slots = ok out ∧ out.val = disk.val ∧
      ByteWrite.drain c.flush events [] [out.slice] = ok (written,rest,part.val) ∧
      (written = true → c.flush = true ∧ part.val = disk.val) ∧
      (written = false → crashReceipt old part.val written c = some old) ∧
      (part.val = disk.val ∨
        (part.val.length < disk.val.length ∧ written = false ∧
          ∃ failed, reservedDecode reserve fuel part = ok (failed,none) ∧
            ∀ start front reader, reservedOpen reserve fuel part start front reader =
              ok (if failed then .allocation else .invalidReceipt))) := by
  obtain ⟨slots,out,write,same,_,_⟩ := encodedHistory run
  obtain ⟨written,rest,bs,drain,spec⟩ := ByteWrite.blocks c.flush events [] [out.slice]
  have payload : [] ++ ByteWrite.payload [out.slice] = disk.val := by
    simp [ByteWrite.payload]; exact same
  rw [payload] at spec
  have full : written = true → c.flush = true ∧ bs = disk.val := by
    intro h
    simpa [h] using spec
  obtain ⟨tail,cut⟩ : ∃ tail, bs ++ tail = disk.val := by
    cases written with
    | true => exact ⟨[],by simpa using (full rfl).2⟩
    | false => exact spec
  have size := congrArg List.length cut
  rw [List.length_append] at size
  have fit : bs.length ≤ Usize.max := Nat.le_trans (by omega : bs.length ≤ disk.val.length) disk.property
  let part := Slice.from bs fit
  have val : part.val = bs := by simp [part]
  refine ⟨slots,out,written,rest,part,write,same,by rw [val,drain],by rw [val]; exact full,?_,?_⟩
  · intro h
    simp [receiptCut,h]
  · by_cases empty : tail = []
    · left; simpa [val,empty] using cut
    have short : part.val.length < disk.val.length := by
      rw [val]
      have := List.length_pos_iff.mpr empty
      omega
    have failed : written = false := by
      by_contra h
      have eq := (full (by simpa using h)).2
      rw [val,eq] at short
      omega
    exact .inr ⟨short,failed,tornOpen run part tail (by rw [val,cut]) empty fuel reserve⟩

theorem flushFailure (old : Bytes) (out : Encoded) (events : ByteWrite.Events)
    (c : SaveCut) (failed : c.flush = false) :
    saveReceipt old [out.slice] events c = ok (false,some old) := by
  obtain ⟨written,rest,bs,drain,spec⟩ := ByteWrite.blocks c.flush events [] [out.slice]
  cases written with
  | false => simp [saveReceipt,drain,confirmed,receiptCut]
  | true => simp [failed] at spec

theorem emptyTransfer (xs : SlotsOut) (flush : Bool) :
    ByteWrite.drain flush [] [] (codec.encode xs) = ok (false,[],[]) := by
  have h : writing.complete_loop ByteWrite.device ([],[]) (singleton 82#u8) =
      ok (false,[],[]) := by
    unfold writing.complete_loop
    rw [loop]
    simp [writing.complete_loop.body,core.slice.Slice.is_empty,singleton,ByteWrite.device]
  simp [codec,encode,ByteWrite.drain,writing.complete,h]

theorem refineTransfer (old : SlotsOut) (slots : SlotSlice) (out : Encoded)
    (write : replica.encode_receipts slots = ok out)
    (fit : (encode slots.val).length ≤ Usize.max)
    (events : ByteWrite.Events) (c : SaveCut) :
    ∃ written rest bs, ByteWrite.drain c.flush events [] [out.slice] = ok (written,rest,bs) ∧
      saveReceipt (encode old) [out.slice] events c =
      durableCut codec old slots.val (if written then (codec.encode slots.val).flatMap fullEvents else []) c := by
  obtain ⟨v,h,bytes⟩ := encodeExact slots fit
  rw [write] at h
  simp at h
  subst v
  obtain ⟨written,rest,bs,drain,spec⟩ := ByteWrite.blocks c.flush events [] [out.slice]
  have prior : ByteWrite.payload (codec.encode old) = encode old := serialized _
  cases written with
  | false =>
    refine ⟨false,rest,bs,drain,?_⟩
    simp [durableCut,prior,saveReceipt,drain,emptyTransfer,receiptCut]
  | true =>
    have flush : c.flush = true := spec.1
    have all : bs = encode slots.val := by
      have hh := spec.2
      simp [ByteWrite.payload] at hh
      exact hh.trans bytes
    refine ⟨true,rest,bs,drain,?_⟩
    have target : ByteWrite.payload (codec.encode slots.val) = encode slots.val := serialized _
    rw [flush] at drain
    simp [durableCut,prior,saveReceipt,flush,drain,drainAll,target,all]


def singleSave (old : SlotsOut) (slots : SlotSlice) (events : ByteWrite.Events) (c : SaveCut) := do
  let out ← replica.encode_receipts slots
  saveReceipt (encode old) [out.slice] events c

theorem singleRefines (old : SlotsOut) (slots : SlotSlice)
    (fit : (encode slots.val).length ≤ Usize.max)
    (events : ByteWrite.Events) (c : SaveCut) :
    ∃ script, singleSave old slots events c = durableCut codec old slots.val script c := by
  obtain ⟨v,h,_⟩ := encodeExact slots fit
  obtain ⟨written,_,_,_,eq⟩ := refineTransfer old slots v h fit events c
  exact ⟨_,by simp [singleSave,h]; exact eq⟩

theorem singleReserve {s t : Damaged diff} {log disk old} (run : FileRun s t log disk)
    (read : codec.decode disk = some old) (slots : SlotSlice) (next : slots.val = old ++ [none])
    (fit : (encode slots.val).length ≤ Usize.max) (events : ByteWrite.Events) (c : SaveCut)
    {ack after} (save : singleSave old slots events c = ok (ack,some after)) :
    FileRun s t log after := by
  obtain ⟨script,eq⟩ := singleRefines old slots fit events c
  rw [eq,next] at save
  exact .reserveCut run read save

theorem singleAttempt {s t u : Damaged diff} {log disk old p x} (run : FileRun s t log disk)
    (read : codec.decode disk = some old)
    (pending final : SlotSlice) (first : pending.val = old ++ [none])
    (last : final.val = old ++ [receiptInput x.reply])
    (fit : (encode pending.val).length ≤ Usize.max)
    (room : (encode final.val).length ≤ Usize.max)
    {es fs c d reserved ack after}
    (saved : singleSave old pending es c = ok (true,some reserved))
    (step : UnifiedRun t [p] [x] [] u)
    (finish : singleSave (old ++ [none]) final fs d = ok (ack,some after)) :
    FileRun s u (log ++ [x]) after := by
  obtain ⟨_,eq⟩ := singleRefines old pending fit es c
  obtain ⟨_,eq'⟩ := singleRefines (old ++ [none]) final room fs d
  rw [eq,first] at saved
  rw [eq',last] at finish
  exact .attempt run read saved step finish

end ReceiptWire
end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
