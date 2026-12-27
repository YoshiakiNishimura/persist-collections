import ReplicaWireTransfer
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

structure Cuts where
  reserve : ByteWrite.Events
  finish : ByteWrite.Events
  before : SaveCut
  after : SaveCut

-- Model refusal before the encoder is called on an unrepresentable stream.
def guardedSave (old next : SlotsOut) (es : ByteWrite.Events) (c : SaveCut) :=
  if h : (encode next).length ≤ Usize.max then
    singleSave old (Slice.from next (by
      have := enough next
      simp [encode] at h
      omega)) es c
  else ok (false,some (encode old))

theorem guardedTotal (old next : SlotsOut) (es : ByteWrite.Events) (c : SaveCut) :
    ∃ ack disk, guardedSave old next es c = ok (ack,some disk) ∧
      (ack = true → disk = encode next) := by
  unfold guardedSave
  split
  · rename_i h
    have size : next.length ≤ Usize.max := by
      have := enough next
      simp [encode] at h
      omega
    obtain ⟨a,b,eq,_,yes⟩ := singleTotal old (Slice.from next size) (by simpa using h) es c
    exact ⟨a,b,eq,by simpa using yes⟩
  · exact ⟨false,_,rfl,by simp⟩

theorem guardedRefines (old next : SlotsOut) (es : ByteWrite.Events) (c : SaveCut) :
    ∃ script, guardedSave old next es c = durableCut codec old next script c := by
  unfold guardedSave
  split
  · rename_i h
    have size : next.length ≤ Usize.max := by
      have := enough next
      simp [encode] at h
      omega
    obtain ⟨script,eq⟩ := singleRefines old (Slice.from next size) (by simpa using h) es c
    refine ⟨script,?_⟩
    rw [eq]
    simp
  · refine ⟨[],?_⟩
    have prior : ByteWrite.payload (codec.encode old) = encode old := serialized _
    simp [durableCut,saveReceipt,emptyTransfer,receiptCut,confirmed,prior]


def changing {t : Damaged diff} : DiskCommand t → Prop
  | .fault _ _ => False
  | _ => True

inductive Command (t : Damaged diff) (disk : Bytes) (p : OpPolicy diff) (c : Cuts) :
    Damaged diff → Bytes → List PublicStep → Prop where
  | fault {xs bound} : p t = .fault xs bound →
      Command t disk p c (moreDamage t xs bound) disk []
  | refused {old after} : changing (p t) → codec.decode disk = some old →
      guardedSave old (old ++ [none]) c.reserve c.before = ok (false,some after) →
      Command t disk p c t after []
  | attempted {old reserved x u ack after} : codec.decode disk = some old →
      guardedSave old (old ++ [none]) c.reserve c.before = ok (true,some reserved) →
      UnifiedRun t [p] [x] [] u →
      guardedSave (old ++ [none]) (old ++ [receiptInput x.reply]) c.finish c.after =
        ok (ack,some after) →
      Command t disk p c u after [x]

theorem commandTotal {s t : Damaged diff} {disk log} (run : FileRun s t log disk)
    (p : OpPolicy diff) (c : Cuts) :
    ∃ u after rows, Command t disk p c u after rows := by
  obtain ⟨old,read,_⟩ := recoverFile run
  by_cases update : changing (p t)
  · obtain ⟨held,reserved,save,_⟩ := guardedTotal old (old ++ [none]) c.reserve c.before
    cases held with
    | false => exact ⟨_,_,_,.refused update read save⟩
    | true =>
      have one : ∃ x u, UnifiedRun t [p] [x] [] u := by
        cases cmd : p t with
        | write a =>
          obtain ⟨e,u,h⟩ := damageTotal t a
          exact ⟨_,_,.write cmd h .nil⟩
        | repair a =>
          obtain ⟨e,u,h⟩ := repairCarryTotal t a
          exact ⟨_,_,.repair cmd h .nil⟩
        | fault => simp [cmd,changing] at update
      obtain ⟨x,u,step⟩ := one
      obtain ⟨_,_,finish,_⟩ := guardedTotal (old ++ [none]) (old ++ [receiptInput x.reply])
        c.finish c.after
      exact ⟨_,_,_,.attempted read save step finish⟩
  · cases cmd : p t with
    | fault xs bound => exact ⟨_,_,_,.fault cmd⟩
    | _ => simp [cmd,changing] at update

theorem commandSound {s t u : Damaged diff} {disk log p c after rows}
    (run : FileRun s t log disk) (cmd : Command t disk p c u after rows) :
    FileRun s u (log ++ rows) after := by
  cases cmd with
  | fault h => simpa using FileRun.fault run (.fault h .nil)
  | refused _ read save =>
    obtain ⟨_,eq⟩ := guardedRefines _ _ c.reserve c.before
    rw [eq] at save
    simpa using FileRun.reserveCut run read save
  | attempted read save step finish =>
    obtain ⟨_,eq⟩ := guardedRefines _ _ c.reserve c.before
    obtain ⟨_,last⟩ := guardedRefines _ _ c.finish c.after
    rw [eq] at save
    rw [last] at finish
    exact .attempt run read save step finish

end ReceiptWire
end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
