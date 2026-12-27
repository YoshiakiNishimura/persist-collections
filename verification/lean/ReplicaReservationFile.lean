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

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
