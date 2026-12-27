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


theorem savedBound {old next : SlotsOut} {es c ack disk}
    (fit : (encode old).length ≤ Usize.max)
    (save : guardedSave old next es c = ok (ack,some disk)) :
    disk.length ≤ Usize.max ∧ (ack = true → (encode next).length ≤ Usize.max) := by
  unfold guardedSave at save
  split at save
  · rename_i h
    have size : next.length ≤ Usize.max := by
      have := enough next
      simp [encode] at h
      omega
    obtain ⟨a,b,eq,choice,_⟩ := singleTotal old (Slice.from next size) (by simpa using h) es c
    rw [eq] at save
    simp at save
    simp at choice
    exact ⟨by rcases choice with rfl|rfl <;> simp_all,fun _ => h⟩
  · simp at save
    simp_all

theorem commandBound {t u : Damaged diff} {disk p c after rows}
    (fit : disk.length ≤ Usize.max) (cmd : Command t disk p c u after rows) :
    after.length ≤ Usize.max := by
  cases cmd with
  | fault => exact fit
  | refused _ read save =>
    rw [← ((canonical _ _ _).mp read).1] at fit
    exact (savedBound fit save).1
  | attempted read save _ finish =>
    rw [← ((canonical _ _ _).mp read).1] at fit
    exact (savedBound ((savedBound fit save).2 rfl) finish).1

abbrev Script (d : Bool) := List (OpPolicy d × Cuts)

inductive Commands : Damaged diff → Bytes → Script diff → Damaged diff → Bytes →
    List PublicStep → Prop where
  | nil {s disk} : Commands s disk [] s disk []
  | cons {s disk p c t part rows rest u after log} : Command s disk p c t part rows →
      Commands t part rest u after log →
      Commands s disk ((p,c)::rest) u after (rows ++ log)

theorem commandsTotal {s t : Damaged diff} {disk log} (run : FileRun s t log disk)
    (script : Script diff) :
    ∃ u after rows, Commands t disk script u after rows := by
  induction script generalizing t disk log with
  | nil => exact ⟨_,_,_,.nil⟩
  | cons pc rest ih =>
    obtain ⟨u,part,rows,cmd⟩ := commandTotal run pc.1 pc.2
    obtain ⟨_,_,_,tail⟩ := ih (commandSound run cmd)
    exact ⟨_,_,_,.cons cmd tail⟩

theorem commandsSound {s t u : Damaged diff} {disk log script after rows}
    (run : FileRun s t log disk) (cmds : Commands t disk script u after rows)
    (fit : disk.length ≤ Usize.max) :
    FileRun s u (log ++ rows) after ∧ after.length ≤ Usize.max := by
  induction cmds generalizing log with
  | nil => exact ⟨by simpa using run,fit⟩
  | cons cmd _ ih =>
    simpa using ih (commandSound run cmd) (commandBound fit cmd)


theorem commandsSplit {s u : Damaged diff} {disk after rows}
    (pre rest : Script diff) (cmds : Commands s disk (pre ++ rest) u after rows) :
    ∃ t part log more, Commands s disk pre t part log ∧ Commands t part rest u after more ∧
      rows = log ++ more := by
  induction pre generalizing s disk rows with
  | nil => exact ⟨_,_,_,_,.nil,cmds,rfl⟩
  | cons pc pre ih =>
    cases cmds with
    | cons cmd tail =>
      obtain ⟨t,part,log,more,head,suffix,eq⟩ := ih tail
      exact ⟨_,_,_,_,.cons cmd head,suffix,by simp [eq]⟩

theorem commandsPrefixCTL {s u : Damaged diff} {after rows}
    (pre rest : Script diff) (cmds : Commands s (encode []) (pre ++ rest) u after rows)
    (start : Word) (exactStart : start.val = s.recovered.round.head.val)
    (fuel : Std.Usize) {E : Type} (reserve : Reservations E) :
    ∃ t, ∃ disk : Input, ∃ log more,
      Commands s (encode []) pre t disk.val log ∧ Commands t disk.val rest u after more ∧
      rows = log ++ more ∧
    ∃ input : SlotSlice, ∃ out, replica.encode_receipts input = ok out ∧ out.val = disk.val ∧
      JointRun s t log input.val .idle ∧ ∃ final,
      let slots := input.val
      encode slots = disk.val ∧
      checkedReplay (start,start) slots = ok (some final) ∧
      AG (machine diff) (point t.recovered) (guarantee (machine diff) (version s.recovered)) ∧
      ∀ front, ((¬ ∃ x ∈ front, pullFault x) → ∃ rest, PartialListing t.recovered front rest) →
      ∀ images other,
      let result := reservedOpen reserve fuel out.slice start front (atHead t.recovered images other)
      (result = ok .allocation ∧ ∃ pre x rest e, slots = pre ++ x :: rest ∧
        encode (pre ++ x :: rest) = disk.val ∧
        pre.length < fuel.val ∧ reserve pre.reverse x = .Err e ∧
        grantedPath (permissions reserve) [] pre) ∨
      result = ok (if slots.length > fuel.val then .invalidReceipt else
        .scanned (if (¬ ∃ x ∈ front, pullFault x) ∧ observedDir front (roundGen diff t.recovered.round) ∧
          final.2.val = t.recovered.round.head.val then
          ([roundGen diff t.recovered.round],some (raw (log.foldl advanceRead (readState s)).2.val))
        else ([],none))) := by
  obtain ⟨t,part,log,more,head,suffix,eq⟩ := commandsSplit pre rest cmds
  obtain ⟨run,fit⟩ := commandsSound .start head (by simp [encode,body]; scalar_tac)
  let disk := Slice.from part fit
  have same : disk.val = part := by simp [disk]
  have valid : FileRun s t log disk.val := by rw [same]; simpa using run
  exact ⟨t,disk,log,more,by rw [same]; exact head,by rw [same]; exact suffix,eq,
    encodedOpenCTL valid start exactStart fuel reserve⟩

end ReceiptWire
end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
