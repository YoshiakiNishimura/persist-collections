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

end ReceiptWire
end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
