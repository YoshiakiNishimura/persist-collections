import ReplicaStrictDirectory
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

def strictProbes (xs : List RawPull) := (xs.map validatePull).map asProbe

theorem strictReads (xs : List RawPull) (m : Word) (r : ImageReader) :
    readSelected m (strictScan xs) r = readSelected m (probeScan (strictProbes xs)) r := by
  rw [strictScan,rawScanEq,codedReadEq]; rfl

theorem strictFailure (xs : List RawPull) (failed : probeFailures (strictProbes xs))
    (m : Word) (r : ImageReader) : readSelected m (strictScan xs) r = ok ([],none) := by
  rw [strictReads,failedProbes failed]
  simp [readSelected,afterAcquire]

def CompleteIfClean (w : World diff) (xs : List RawPull) :=
  ¬ probeFailures (strictProbes xs) → ∃ tails rows after,
    DirectoryWalk (dirents w.generations tails) rows [] ∧ PrivateChanges rows after ∧
    List.Forall₂ FallibleDirent (strictProbes xs) after

theorem strictStale (w : World diff) (xs : List RawPull) (listing : CompleteIfClean w xs)
    (minimum : Word) (lt : w.round.head.val < minimum.val) (r : ImageReader) :
    readSelected minimum (strictScan xs) r = ok ([],none) := by
  by_cases fail : probeFailures (strictProbes xs)
  · exact strictFailure xs fail minimum r
  obtain ⟨tails,_,_,walk,changes,paired⟩ := listing fail
  rw [strictReads]
  exact privateStale w minimum lt tails walk changes (cleanProbes paired fail) r

theorem strictRecovery {s t : Damaged diff} {ops log bs} (run : UnifiedRun s ops log bs t)
    (start : Word) (pos : 0 < start.val) (prior : start.val ≤ s.recovered.round.head.val) :
    ∃ m : Word, m.val = savedFloor start log ∧ ∀ xs, CompleteIfClean t.recovered xs →
      ∀ slots other, readSelected m (strictScan xs) (atHead t.recovered slots other) =
        if probeFailures (strictProbes xs) then ok ([],none) else
        ok ([roundGen diff t.recovered.round],some (raw (log.foldl advanceRead (readState s)).2.val)) := by
  obtain ⟨m,eq,_,success⟩ := privateOpen run start pos prior
  refine ⟨m,eq,?_⟩
  intro xs listing slots other
  split
  · exact strictFailure _ ‹_› _ _
  · rename_i clean
    obtain ⟨tails,_,_,walk,changes,paired⟩ := listing clean
    rw [strictReads]
    exact success tails _ _ _ walk changes (cleanProbes paired clean) slots other

def pullFault : RawPull → Prop
  | .error _ => True
  | .ok (b,stat) =>
    let bytes := raw b.val
    ¬ bytes.toByteArray.IsValidUTF8 ∨
      (bytes ≠ [46] ∧ bytes ≠ [46,46] ∧ bytes ≠ lockBytes ∧ bytes.take 9 ≠ privatePrefix ∧
        ∃ code, stat () = .error code)

theorem pullFaultEq (x : RawPull) :
    pullFault x ↔ (let p := asProbe (validatePull x)
      keepProbe p = true ∧ ∃ code, (metadataProbe p.1 p.2).2 = .error code) := by
  cases x with
  | error code => exact ⟨fun _ => ⟨rfl,code,rfl⟩,fun _ => trivial⟩
  | ok pair =>
    obtain ⟨b,stat⟩ := pair
    by_cases good : (raw b.val).toByteArray.IsValidUTF8
    · by_cases skip : raw b.val = lockBytes ∨ (raw b.val).take 9 = privatePrefix
      · simp [pullFault,validatePull,good,asProbe,metadataProbe,skip]
        grind
      · cases hit : stat () <;>
          simp [pullFault,validatePull,good,asProbe,metadataProbe,skip,hit,Except.map,
            keepProbe,keepName]
        grind
    · rw [show validatePull (.ok (b,stat)) = .error 0 by simp [validatePull,good]]
      exact ⟨fun _ => ⟨rfl,0,rfl⟩,fun _ => Or.inl good⟩

theorem rawFaults (xs : List RawPull) :
    probeFailures (strictProbes xs) ↔ ∃ x ∈ xs, pullFault x := by
  constructor
  · rintro ⟨p,mem,h⟩
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp mem
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp my
    exact ⟨x,mx,(pullFaultEq x).mpr h⟩
  · rintro ⟨x,mx,h⟩
    exact ⟨_,List.mem_map_of_mem (List.mem_map_of_mem mx),(pullFaultEq x).mp h⟩

theorem rawPrefixStops (front rest : List RawPull) (x : RawPull) (fault : pullFault x)
    (m : Word) (r : ImageReader) :
    readSelected m (strictScan (front ++ x :: rest)) r = ok ([],none) :=
  strictFailure _ ((rawFaults _).mpr ⟨x,by simp,fault⟩) m r

theorem rawRecovery {s t : Damaged diff} {ops log bs} (run : UnifiedRun s ops log bs t)
    (start : Word) (pos : 0 < start.val) (prior : start.val ≤ s.recovered.round.head.val) :
    ∃ m : Word, m.val = savedFloor start log ∧ ∀ xs, CompleteIfClean t.recovered xs →
      ∀ slots other, readSelected m (strictScan xs) (atHead t.recovered slots other) =
        if ∃ x ∈ xs, pullFault x then ok ([],none) else
        ok ([roundGen diff t.recovered.round],some (raw (log.foldl advanceRead (readState s)).2.val)) := by
  simpa only [rawFaults] using strictRecovery run start pos prior

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
