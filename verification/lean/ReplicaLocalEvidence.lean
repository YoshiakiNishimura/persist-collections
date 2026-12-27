import ReplicaRetireScan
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
open MigrationCTL.Phase

theorem traceLocal {d target tree children s os} (trace : DirectoryTrace d target tree children s os)
    {other : PublicTree} (same : other target = tree target) :
    DirectoryTrace d target other children s os := by
  obtain ⟨live,b,prior,old,xs,start,final,fs,edits,origins,steps,names,stored,reads,slots,bad⟩ := trace
  refine ⟨live,b,prior,old,xs,start,final,fs,edits,origins,steps,names,stored,reads,?_,bad⟩
  intro j hj
  simpa only [publicSlots,same] using slots j hj

theorem evidenceLocal {tree target folder inner decode expected}
    (ev : FolderEvidence tree target folder inner decode expected)
    {other : Folders} (same : folderParts other target = folderParts tree target) :
    FolderEvidence other target folder inner decode expected := by
  cases ev with
  | recorded diff s os d kind writer trace policy codec f pre body attempt ops result named accepted checked writes =>
    exact .recorded diff s os d kind writer (traceLocal trace same) policy codec f pre body
      attempt ops result named accepted checked writes

def activeFolder (fs : StageFS) (fd : DirKey) (rows : Nat → ReplicaSize.Row) : Folder :=
  ⟨fs.dirs fd,rows⟩

theorem retireEvidence {old active s t} (ret : Retirement old active s t)
    {tree : Folders} {x : Gen} {rows inner decode expected}
    (lookup : tree x = some (activeFolder s active rows))
    (ev : FolderEvidence tree x (activeFolder s active rows) inner decode expected)
    {other : Folders} (after : other x = some (activeFolder t active rows)) :
    FolderEvidence other x (activeFolder t active rows) inner decode expected := by
  have eq : t.dirs active = s.dirs active := congrArg Staging.names (retireFrame ret)
  have folderEq : activeFolder t active rows = activeFolder s active rows := by
    simp [activeFolder,eq]
  rw [folderEq] at after ⊢
  exact evidenceLocal ev (by simp [folderParts,lookup,after])

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
