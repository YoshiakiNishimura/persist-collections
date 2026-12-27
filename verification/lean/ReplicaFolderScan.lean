import ReplicaNamedCut
import ReplicaFolder
import ReplicaNamedScan
import ReplicaNamedPrefix
import ReplicaReopenCut
import ReplicaPinnedScan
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

structure RootWalk (tree : Folders) (tails : List String) (listing : List RawEntry) : Prop where
  complete : ∃ ys : List Gen, ys.Nodup ∧ ListsTree (folderParts tree) ys ∧
    DirectoryWalk (dirents ys tails) listing []

theorem walkOfTree {tree : Folders} {tails listing n xs}
    (live : Live n xs) (listed : ListsTree (folderParts tree) xs)
    (walk : RootWalk tree tails listing) :
    DirectoryWalk (dirents xs tails) listing [] := by
  obtain ⟨ys,unique,domain,order⟩ := walk.complete
  have nd : xs.Nodup := List.Nodup.of_map Prod.fst (ReplicaNamespace.invariant live).1
  have perm : ys.Perm xs := List.perm_ext_iff_of_nodup unique nd |>.mpr
    (fun y => (domain y).trans (listed y).symm)
  apply DirectoryWalk.complete.mpr
  apply (DirectoryWalk.complete.mp order).trans
  exact .cons _ (.cons _ (.cons _ (List.Perm.append_left _ (perm.map namedDir))))

theorem walkOfCut {before : Folders} {n xs} {next : Gen} {stage : Folder}
    {p kept removed tails listing}
    (prior : Live n xs) (fresh : next.1.val = n+1)
    (listed : ListsTree (folderParts before) xs)
    (walk : RootWalk (folderCut before next n stage p kept removed) tails listing) :
    DirectoryWalk (dirents (cut xs next n p kept removed) tails) listing [] := by
  apply walkOfTree (atCut prior next fresh p kept removed) _ walk
  rw [projectCut]
  exact directoryEntries listed next n stage.parts p kept removed

def chosenFolder (previous stage : Folder) (p : MigrationCTL.Phase) (kept : Bool) :=
  if Replication.visible p kept then stage else previous

theorem boundWinner {before : Folders} {n} {old next : Gen} {previous : Folder}
    (bound : before old = some previous) (fresh : next.1.val = n+1)
    (stage : Folder) (p : MigrationCTL.Phase) (kept removed : Bool) :
    folderCut before next n stage p kept removed (winning old next p kept) =
      some (chosenFolder previous stage p kept) := by
  unfold folderCut winning chosenFolder
  split
  · split <;> simp [fresh,Function.update]
  · exact bound

def openScanned (tree : Folders) (es : List RawEntry) : Result (Option (Gen × Folder)) := do
  let found ← replica.try_newest decimalProducer ⟨es,none,∅⟩
  match found with
  | .Ok (some y) => ok ((tree y).map (fun folder => (y,folder)))
  | _ => ok none

theorem scanCutFolder {before : Folders} {n xs} {old next : Gen} {previous stage : Folder}
    {p kept removed tails listing probes}
    (prior : Live n xs) (top : old.1.val = n) (fresh : next.1.val = n+1)
    (uniform : ∀ y ∈ xs, y.2.1 = next.2.1)
    (bound : before old = some previous) (listed : ListsTree (folderParts before) xs)
    (walk : RootWalk (folderCut before next n stage p kept removed) tails listing)
    (metadata : List.Forall₂ MatchesDirent probes listing) :
    openScanned (folderCut before next n stage p kept removed)
      ((probes.filter keepProbe).map normalizeProbe) =
      ok (some (winning old next p kept,chosenFolder previous stage p kept)) := by
  have mem := (listed old).mpr (by simp [folderParts,bound])
  obtain ⟨live,member,policy⟩ := cutWinner prior mem top fresh p kept removed uniform
  have scan := (priorScan live member policy (walkOfCut prior fresh listed walk) metadata).1
  simp only [openScanned,scan,bind_ok,boundWinner bound fresh,Option.map_some]

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
