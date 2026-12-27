import ReplicaJointRun
import ByteWrite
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

-- A fresh private inode and a previously durable receipt snapshot.
structure SaveCut where
  flush : Bool
  fileSync : Bool
  rename : Bool
  parentSync : Bool
  keepRename : Bool
  fragment : Option ByteWrite.Bytes

def crashReceipt (old out : ByteWrite.Bytes) (written : Bool) (c : SaveCut) :=
  let temp := CrashFS.write out {}
  let synced := written && c.fileSync
  let inode := if synced then CrashFS.fsync temp else temp
  let entry := CrashFS.change {} (synced && c.rename)
  let directory := if c.parentSync then CrashFS.dirsync entry else entry
  if CrashFS.survives directory c.keepRename then CrashFS.afterCrash inode c.fragment
  else some old

def confirmed (written : Bool) (c : SaveCut) :=
  written && c.fileSync && c.rename && c.parentSync

theorem receiptCut (old out : ByteWrite.Bytes) (written : Bool) (c : SaveCut) :
    crashReceipt old out written c =
      some (if written && c.fileSync && c.rename && (c.parentSync || c.keepRename)
            then out else old) := by
  rcases c with ⟨flush,file,rename,parent,keep,fragment⟩
  cases written <;> cases file <;> cases rename <;> cases parent <;> cases keep <;> rfl

def saveReceipt (old : ByteWrite.Bytes) (buffers : List ByteWrite.Buffer)
    (events : ByteWrite.Events) (c : SaveCut) := do
  let (written,_,out) ← ByteWrite.drain c.flush events [] buffers
  ok (confirmed written c,crashReceipt old out written c)

theorem saveReceiptSpec (old : ByteWrite.Bytes) (buffers : List ByteWrite.Buffer)
    (events : ByteWrite.Events) (c : SaveCut) :
    ∃ success disk, saveReceipt old buffers events c = ok (success,some disk) ∧
      (disk = old ∨ disk = ByteWrite.payload buffers) ∧
      (success = true → disk = ByteWrite.payload buffers) := by
  obtain ⟨written,rest,out,run,spec⟩ := ByteWrite.blocks c.flush events [] buffers
  cases written with
  | false =>
    refine ⟨false,old,?_,.inl rfl,by simp⟩
    simp [saveReceipt,run,confirmed,receiptCut]
  | true =>
    have full : out = ByteWrite.payload buffers := by simpa using spec.2
    subst out
    rw [saveReceipt,run]
    simp [receiptCut,confirmed]
    grind

structure ReceiptCodec where
  encode : List (Option Word) → List ByteWrite.Buffer
  decode : ByteWrite.Bytes → Option (List (Option Word))
  roundtrip : ∀ xs, decode (ByteWrite.payload (encode xs)) = some xs

theorem closePending {s t : Damaged diff} {log slots phase}
    (run : JointRun s t log slots phase) :
    JointRun s t log (slotImage slots phase) .idle := by
  apply JointRun.crash run
  generalize slotImage slots phase = xs
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (.inr rfl) ih

def durableCut (codec : ReceiptCodec) (old next : List (Option Word))
    (events : ByteWrite.Events) (c : SaveCut) :=
  saveReceipt (ByteWrite.payload (codec.encode old)) (codec.encode next) events c

theorem jointCut {s t : Damaged diff} {log old next}
    (before : JointRun s t log old .idle) (after : JointRun s t log next .idle)
    (codec : ReceiptCodec) (events : ByteWrite.Events) (c : SaveCut) :
    ∃ success disk slots, durableCut codec old next events c = ok (success,some disk) ∧
      codec.decode disk = some slots ∧ JointRun s t log slots .idle ∧
      (success = true → slots = next) := by
  obtain ⟨success,disk,eq,choice,committed⟩ :=
    saveReceiptSpec (ByteWrite.payload (codec.encode old)) (codec.encode next) events c
  have decoded : ∃ slots, codec.decode disk = some slots ∧ JointRun s t log slots .idle := by
    rcases choice with rfl|rfl
    · exact ⟨_,codec.roundtrip _,before⟩
    · exact ⟨_,codec.roundtrip _,after⟩
  obtain ⟨slots,read,run⟩ := decoded
  refine ⟨success,disk,slots,eq,read,run,?_⟩
  intro okSave
  rw [committed okSave,codec.roundtrip] at read
  exact (Option.some.inj read).symm

theorem finishCut {s t : Damaged diff} {log slots row}
    (run : JointRun s t log slots (.attempted row))
    (codec : ReceiptCodec) (events : ByteWrite.Events) (c : SaveCut) :
    ∃ success disk recovered,
      durableCut codec (slots ++ [none]) (slots ++ [receiptInput row]) events c =
        ok (success,some disk) ∧
      codec.decode disk = some recovered ∧ JointRun s t log recovered .idle ∧
      (success = true → recovered = slots ++ [receiptInput row]) :=
  jointCut (closePending run) (.finish run) codec events c

theorem reserveCut {s t : Damaged diff} {log slots}
    (run : JointRun s t log slots .idle)
    (codec : ReceiptCodec) (events : ByteWrite.Events) (c : SaveCut) :
    ∃ success disk recovered,
      durableCut codec slots (slots ++ [none]) events c = ok (success,some disk) ∧
      codec.decode disk = some recovered ∧ JointRun s t log recovered .idle ∧
      (success = true → recovered = slots ++ [none]) :=
  jointCut run (stranded run) codec events c

theorem confirmedAttempt {s t u : Damaged diff} {log slots p x}
    (run : JointRun s t log slots .idle) (step : UnifiedRun t [p] [x] [] u)
    {codec : ReceiptCodec} {events c disk}
    (saved : durableCut codec slots (slots ++ [none]) events c = ok (true,some disk)) :
    codec.decode disk = some (slots ++ [none]) ∧
    JointRun s u (log ++ [x]) slots (.attempted x.reply) := by
  obtain ⟨success,bytes,recovered,eq,read,_,commit⟩ := reserveCut run codec events c
  rw [saved] at eq
  simp at eq
  obtain ⟨rfl,rfl⟩ := eq
  rw [commit rfl] at read
  exact ⟨read,.publish (.reserve run) step⟩

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
