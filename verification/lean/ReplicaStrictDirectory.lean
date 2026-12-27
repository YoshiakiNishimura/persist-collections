import ReplicaRawDirectory
import ReplicaNameUTF8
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

def validEntry (e : RawEntry) :=
  ∀ bytes, e.1 = some bytes → bytes.toByteArray.IsValidUTF8

theorem stringValid (s : String) (d : Bool) : validEntry (stringEntry s d) := by
  intro bytes eq
  simp [stringEntry] at eq
  subst bytes
  have eq : s.toByteArray.data.toList.toByteArray = s.toByteArray := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    exact List.toList_data_toByteArray
  rw [eq]; exact s.isValidUTF8

theorem listingValid (xs : List Gen) (tails : List String) :
    ∀ e ∈ dirents xs tails, validEntry e := by
  intro e mem
  simp only [dirents,baseline,List.mem_cons,List.mem_append,List.mem_map] at mem
  rcases mem with rfl|rfl|rfl|⟨s,_,rfl⟩|⟨g,_,rfl⟩
  · exact stringValid "." true
  · exact stringValid ".." true
  · exact stringValid _ _
  · exact stringValid _ _
  · intro bytes eq
    simp [namedDir] at eq
    subst bytes
    exact asciiValid _ (asciiName g)

theorem changesValid {before after} (changes : PrivateChanges before after)
    (h : ∀ e ∈ before, validEntry e) : ∀ e ∈ after, validEntry e := by
  induction changes with
  | same => exact h
  | add _ names perm ih =>
    intro e he
    rcases List.mem_append.mp (perm.mem_iff.mp he) with added|prior
    · obtain ⟨s,_,rfl⟩ := List.mem_map.mp added
      exact stringValid _ _
    · exact ih e prior
  | drop _ names perm ih =>
    intro e he
    exact ih e (perm.mem_iff.mpr (List.mem_append.mpr (.inr he)))

def validatePull : RawPull → RawPull
  | .error code => .error code
  | .ok (b,stat) =>
    if (raw b.val).toByteArray.IsValidUTF8 then .ok (b,stat) else .error 0

def strictScan (xs : List RawPull) := rawScan (xs.map validatePull)

theorem validatedNames {xs : List RawPull} {rows}
    (paired : List.Forall₂ (fun p e => p.1 = e.1) (xs.map asProbe) rows)
    (valid : ∀ e ∈ rows, validEntry e) : xs.map validatePull = xs := by
  induction xs generalizing rows with
  | nil => rfl
  | cons x xs ih =>
    cases paired with
    | cons h tail =>
      rw [List.map_cons,ih tail (fun e he => valid e (by simp [he]))]
      cases x with
      | error code => rfl
      | ok pair =>
        obtain ⟨b,stat⟩ := pair
        have good : (raw b.val).toByteArray.IsValidUTF8 :=
          valid _ (by exact List.mem_cons_self) _ h.symm
        simp [validatePull,good]

theorem malformedNotNavigation (b : Buffer) (bad : ¬ (raw b.val).toByteArray.IsValidUTF8) :
    replica.navigation_entry b = ok false := by
  rw [navigationMatch]
  have kept : keepName (some (raw b.val)) = true := by
    have no1 : raw b.val ≠ [46] := by
      intro eq; rw [eq] at bad; exact bad (asciiValid _ (by simp))
    have no2 : raw b.val ≠ [46,46] := by
      intro eq; rw [eq] at bad; exact bad (asciiValid _ (by simp))
    simp [keepName,no1,no2]
  rw [kept]; rfl

theorem invalidNameStops (front rest : List RawPull) (b : Buffer) (stat : Unit → Except Nat Bool)
    (bad : ¬ (raw b.val).toByteArray.IsValidUTF8) {g}
    (clean : scanEvents none (rawEvents (front.map validatePull)) = .ok g) :
    strictScan (front ++ .ok (b,stat)::rest) = ok (.Err 0) := by
  rw [strictScan,List.map_append,List.map_cons,show validatePull (.ok (b,stat)) = .error 0 by simp [validatePull,bad],rawScan,replica.try_newest]
  exact runsResult _ (stopAtDirectoryError _ (rest.map validatePull) 0 clean)

theorem strictOpen {s t : Damaged diff} {ops log bs} (run : UnifiedRun s ops log bs t)
    (start : Word) (pos : 0 < start.val) (prior : start.val ≤ s.recovered.round.head.val) :
    ∃ minimum : Word, minimum.val = savedFloor start log ∧ 0 < minimum.val ∧
      ∀ tails rows after (xs : List RawPull), DirectoryWalk (dirents t.recovered.generations tails) rows [] →
      PrivateChanges rows after → List.Forall₂ MatchesDirent (xs.map asProbe) after →
      ∀ slots other, readSelected minimum (strictScan xs) (atHead t.recovered slots other) =
        ok ([roundGen diff t.recovered.round],some (raw (log.foldl advanceRead (readState s)).2.val)) := by
  obtain ⟨minimum,eq,positive,openEq⟩ := privateOpen run start pos prior
  refine ⟨minimum,eq,positive,?_⟩
  intro tails rows after xs walk changes paired slots other
  have valid := changesValid changes (fun e he => listingValid _ _ e ((DirectoryWalk.complete.mp walk).mem_iff.mp he))
  rw [strictScan,validatedNames (paired.imp (fun _ _ h => h.1)) valid,rawScanEq,codedReadEq]
  exact openEq tails rows after _ walk changes paired slots other

theorem strictFallibleOpen {s t : Damaged diff} {ops log bs} (run : UnifiedRun s ops log bs t)
    (start : Word) (pos : 0 < start.val) (prior : start.val ≤ s.recovered.round.head.val)
    (tails : List String) {rows after} {xs : List RawPull}
    (walk : DirectoryWalk (dirents t.recovered.generations tails) rows [])
    (changes : PrivateChanges rows after) (paired : List.Forall₂ FallibleDirent (xs.map asProbe) after) :
    ∃ minimum : Word, minimum.val = savedFloor start log ∧
      (probeFailures (xs.map asProbe) → ∀ reader, readSelected minimum (strictScan xs) reader = ok ([],none)) ∧
      ∀ slots other, (readSelected minimum (strictScan xs) (atHead t.recovered slots other) =
        ok ([roundGen diff t.recovered.round],some (raw (log.foldl advanceRead (readState s)).2.val))
        ↔ ¬ probeFailures (xs.map asProbe)) := by
  have valid := changesValid changes (fun e he => listingValid _ _ e ((DirectoryWalk.complete.mp walk).mem_iff.mp he))
  have eq := validatedNames (xs := xs) (paired.imp (fun _ _ h => h.1)) valid
  have reads (m : Word) (r : ImageReader) :
      readSelected m (strictScan xs) r = readSelected m (probeScan (xs.map asProbe)) r := by
    rw [strictScan,eq,rawScanEq,codedReadEq]
  simp only [reads]
  exact fallibleOpen run start pos prior tails walk changes paired

theorem errorNoReads (xs : List RawPull) (code : Nat) (mem : .error code ∈ xs.map validatePull)
    (m : Word) (r : ImageReader) : readSelected m (strictScan xs) r = ok ([],none) := by
  have fail : probeFailures ((xs.map validatePull).map asProbe) :=
    ⟨asProbe (.error code),List.mem_map_of_mem mem,rfl,code,rfl⟩
  rw [strictScan,rawScanEq,codedReadEq]
  rw [failedProbes fail]; simp [readSelected,afterAcquire]

theorem malformedNoReads (xs : List RawPull) (b : Buffer) (stat : Unit → Except Nat Bool)
    (mem : .ok (b,stat) ∈ xs) (bad : ¬ (raw b.val).toByteArray.IsValidUTF8)
    (m : Word) (r : ImageReader) : readSelected m (strictScan xs) r = ok ([],none) :=
  errorNoReads xs 0 (List.mem_map.mpr ⟨_,mem,by simp [validatePull,bad]⟩) m r

theorem iteratorNoReads (xs : List RawPull) (code : Nat) (mem : .error code ∈ xs)
    (m : Word) (r : ImageReader) : readSelected m (strictScan xs) r = ok ([],none) :=
  errorNoReads xs code (List.mem_map.mpr ⟨_,mem,rfl⟩) m r

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
