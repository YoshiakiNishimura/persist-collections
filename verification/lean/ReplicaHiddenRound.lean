import ReplicaNamedCrash
import ReplicaPrivateRetry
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

def inFolder (folder : Folder) (id : Nat) :=
  ∃ path file, folder.parts path = some file ∧ file.id = id

theorem hiddenResponses {folder : Folder} {fs : Inodes} {stage}
    (run : PrivateRun (inFolder folder) fs.stored stage)
    (path : Nat → Nat → Nat) (damage : PartKey → ReplicaSize.Row) :
    folderResponse folder path (stagedInodes fs stage) damage =
      folderResponse folder path fs damage := by
  funext k
  unfold folderResponse
  cases hit : folder.parts (path k.1 k.2) with
  | none => rfl
  | some file =>
    have same := (privateInvariant run).2 file.id ⟨_,_,hit,rfl⟩
    by_cases bad : file.id ∈ fs.bad
    · simp [observedRows,stagedInodes,bad]
    · simp [observedRows,stagedInodes,bad,fs.stable _ bad,same]

theorem hiddenFiles {folder : Folder} {fs : Inodes} {stage}
    (run : PrivateRun (inFolder folder) fs.stored stage)
    (path : Nat → Nat → Nat) (five : Bool) (count : Nat) (damage : PartKey → ReplicaSize.Row) :
    folderFiles folder path (stagedInodes fs stage) five count damage =
      folderFiles folder path fs five count damage := by
  rw [folderFiles,folderFiles,hiddenResponses run]

theorem hiddenRestart {diff xs r last} (hist : CrashRounds diff xs r last)
    {tree : Folders} {folder : Folder} {path fs damage stage}
    (bound : tree (roundGen diff r) = some folder)
    (files : r.files = folderFiles folder path fs r.store.five r.plan.parts.length damage)
    (run : PrivateRun (inFolder folder) fs.stored stage)
    {after} (changes : PrivateChanges (baseline xs []) after)
    (ghost : Nat → ReplicaVote.Slots) :
    let disk := stagedInodes fs stage
    let reopened := { r with files := folderFiles folder path disk r.store.five r.plan.parts.length damage }
    openScanned tree after = ok (some (roundGen diff r,folder)) ∧
    CrashRounds diff xs reopened last ∧ last ≤ reopened.head.val ∧
    readFolder tree after path disk damage ghost r.vote r.store =
      ok (some (raw r.bytes.val)) ∧
    ∃ p, readNamedPrior reopened.files ghost r.vote r.head diff r.store =
      ok (some p) ∧ p.current = r.bytes := by
  intro disk reopened
  obtain ⟨history,cache,uniform,lower⟩ := crashInvariant hist
  have scan := (privateScan changes).trans (scanBaseline cache uniform [])
  have opened : openScanned tree after = ok (some (roundGen diff r,folder)) := by
    simp only [openScanned,scan,bind_ok,bound,Option.map_some]
  have same : folderFiles folder path disk r.store.five r.plan.parts.length damage = r.files :=
    (hiddenFiles run path _ _ damage).trans files.symm
  have eq : reopened = r := by unfold reopened; rw [same]
  rw [eq]
  obtain ⟨full,prior⟩ := historyRead history ghost
  refine ⟨opened,hist,lower,?_,prior⟩
  have mode : decide ((roundGen diff r).2.2 = UnitKind.diff) = diff := by
    cases diff <;> simp [roundGen]
  simp only [readFolder,opened,bind_ok,mode,same]
  exact full

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
