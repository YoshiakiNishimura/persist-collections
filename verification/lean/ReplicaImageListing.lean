import ReplicaImageGeneration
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

def probeOf (row : RawEntry) : ProbeInput := (row.1,fun _ => .ok row.2)

theorem probesOf (rows : List RawEntry) :
    List.Forall₂ MatchesDirent (rows.map probeOf) rows := by
  induction rows with
  | nil => exact .nil
  | cons x xs ih => exact .cons ⟨rfl,fun _ => ⟨rfl,fun _ _ _ => rfl⟩⟩ ih

def listImage (rows : List RawEntry) :=
  replica.try_newest decimalProducer
    ⟨((rows.map probeOf).filter keepProbe).map normalizeProbe,none,∅⟩

theorem listPermutation (w : World diff) (tails : List String) (rows : List RawEntry)
    (perm : rows.Perm (dirents w.generations tails)) :
    listImage rows = ok (.Ok (some (roundGen diff w.round))) :=
  (scanned w).2 tails rows _ (DirectoryWalk.complete.mpr perm) (probesOf rows)

theorem listCanonical (w : World diff) (tails : List String) :
    listImage (dirents w.generations tails) = ok (.Ok (some (roundGen diff w.round))) :=
  listPermutation w tails _ (List.Perm.refl _)

theorem listReverse (w : World diff) (tails : List String) :
    listImage (dirents w.generations tails).reverse = listImage (dirents w.generations tails) :=
  (listPermutation w tails _ (List.reverse_perm _)).trans (listCanonical w tails).symm

theorem pairedListings {E : Type} {s : Ledger diff} (c : Cycle s) (cause : replica.Barrier → E)
    {head l} (alloc : cachedNext (roundGen diff s.now.world.round) false = some head)
    (lost : lostRun c head cause = ok (.Uncertain,l)) :
    ∀ b : Bool, ∃ t e,
      cycleStep s (imageOp c (.replyLost b)) e t ∧
      SafeFrom s.now.world t.now.world ∧ ReaderSafe s t ∧
      t.now.world.round.head.val = (if b then s.now.world.round.head.val+1 else s.now.world.round.head.val) ∧
      (∀ tails, listImage (dirents t.now.world.generations tails) =
        ok (.Ok (some (roundGen diff t.now.world.round)))) ∧
      readsImage t.now.world (if b then c.request.bytes else s.now.world.round.bytes) := by
  intro b
  obtain ⟨t,e,step,safe,rs,_,_,scan,read⟩ := (uncertainHeads c cause alloc lost).2 b
  exact ⟨t,e,step,safe,rs,scan.1,listCanonical _,read⟩

theorem uniqueNames (w : World diff) (tails : List String) (distinct : tails.Nodup)
    (rows : List RawEntry) (perm : rows.Perm (dirents w.generations tails)) :
    ((rows.filter (fun e => keepName e.1)).map Prod.fst).Nodup := by
  obtain ⟨_,_,_,unique⟩ := baselineFacts (cacheInvariant (crashInvariant w.history).2.1).1 tails distinct
  have h := perm.filter (fun e => keepName e.1)
  rw [filterDirents] at h
  exact (h.map Prod.fst).nodup_iff.mpr unique

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
