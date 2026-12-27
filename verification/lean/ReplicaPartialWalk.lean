import ReplicaHeadCoverage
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

theorem extendPrivate {rows after} (h : PrivateChanges rows after) (rest : List RawEntry) :
    PrivateChanges (rows ++ rest) (after ++ rest) := by
  induction h with
  | same => exact .same _
  | add _ names perm ih =>
    apply PrivateChanges.add ih names
    simpa only [List.append_assoc] using perm.append_right rest
  | drop _ names perm ih =>
    apply PrivateChanges.drop ih names
    simpa only [List.append_assoc] using perm.append_right rest

def PartialListing (w : World diff) (front : List RawPull) (rest : List RawEntry) :=
  ∃ tails rows after, DirectoryWalk (dirents w.generations tails) rows rest ∧
    PrivateChanges rows after ∧ List.Forall₂ FallibleDirent (front.map asProbe) after

theorem appendProbes {ps rows} (paired : List.Forall₂ MatchesDirent ps rows) (rest : List RawEntry) :
    List.Forall₂ MatchesDirent (ps ++ rest.map probeOf) (rows ++ rest) := by
  induction paired with
  | nil => exact probesOf rest
  | cons h _ ih => exact .cons h ih

theorem extendWalk (w : World diff) (front : List RawPull) (rest : List RawEntry)
    (listing : PartialListing w front rest) (good : ¬ ∃ x ∈ front, pullFault x) :
    ∃ tails rows after, DirectoryWalk (dirents w.generations tails) rows [] ∧
      PrivateChanges rows after ∧
      List.Forall₂ MatchesDirent (strictProbes front ++ rest.map probeOf) after := by
  obtain ⟨tails,rows,after,walk,changes,paired⟩ := listing
  have valid := changesValid changes (fun e he =>
    listingValid _ _ e (walk.account.mem_iff.mp (List.mem_append.mpr (.inl he))))
  have eq : strictProbes front = front.map asProbe := by
    rw [strictProbes,validatedNames (paired.imp (fun _ _ h => h.1)) valid]
  rw [← eq] at paired
  have matched := cleanProbes paired (mt (rawFaults _).mp good)
  refine ⟨tails,rows ++ rest,after ++ rest,DirectoryWalk.complete.mpr walk.account,
    extendPrivate changes rest,?_⟩
  exact appendProbes matched rest

theorem walkWinner (w : World diff) (front : List RawPull) (rest : List RawEntry)
    (listing : PartialListing w front rest) (good : ¬ ∃ x ∈ front, pullFault x) :
    probeScan (strictProbes front ++ rest.map probeOf) = ok (.Ok (some (roundGen diff w.round))) := by
  obtain ⟨tails,_,_,walk,changes,paired⟩ := extendWalk w front rest listing good
  exact privateWinner w tails walk changes paired

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
