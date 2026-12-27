import ReplicaStageCleanup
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

-- None denotes the absence of a finish call (including unwinding before finish).
def requestsRemoval (exit : Option replica.Outcome) (check : Option Bool) :=
  match exit with
  | some .Rejected => check.getD false
  | _ => false

def ExplicitCleanup (fd : DirKey) (exit : Option replica.Outcome) (heldOK : Bool)
    (s t : StageFS) :=
  if requestsRemoval exit (matchesStage fd heldOK s.named) then Unlinks fd s t else t = s

theorem finishEq (fd : DirKey) (r : replica.Outcome) (heldOK : Bool) (s t : StageFS) :
    ExplicitCleanup fd (some r) heldOK s t ↔ CleanupRun fd r heldOK s t := by
  cases r <;> simp [ExplicitCleanup,CleanupRun,requestsRemoval,keepStage]
  split <;> simp_all

theorem onlyExplicit {fd exit heldOK s t}
    (step : ExplicitCleanup fd exit heldOK s t) (changed : t ≠ s) :
    exit = some .Rejected ∧ heldOK = true ∧ s.named = some fd := by
  cases exit with
  | none => exact (changed step).elim
  | some r =>
    rw [finishEq] at step
    unfold CleanupRun at step
    split at step
    · exact (changed step).elim
    next h =>
      obtain ⟨e,a,b⟩ := (cleanupGuard _ _ _ _).mp (by simpa using h)
      exact ⟨congrArg some e,a,b⟩

theorem noFinish (fd : DirKey) (heldOK : Bool) (s t : StageFS) :
    ExplicitCleanup fd none heldOK s t ↔ t = s := by rfl

theorem explicitCleanupCTL {c q w last} (h : History c q (w,pinned,running) last)
    {live fd initial stageFS destination after syncStage renamed syncParent good}
    (steps : AtStage live fd initial stageFS)
    {n} {xs : List Gen} {g : Gen} (hist : CacheHistory n xs g false) (x : Gen) (alloc : cachedNext g false = some x.1)
    (five : Bool) (policy : ∀ y ∈ xs, y.2.1 = five) (next : x.2.1 = five)
    {state : CacheState} {tag} (run : replica.publish (fileCallbacks x
      (publishGates fd stageFS destination after syncStage renamed syncParent) good) ((g,false),none) five =
      ok (.Uncertain,state,tag))
    {heldOK postRename finalFS} (cleanup : ExplicitCleanup fd (some .Uncertain) heldOK postRename finalFS)
    (attrs : Side → Payload) (decode : Data → Option Replication.Bundle)
    (inner : Payload → Option Manifest)
    {before : Folders} (listed : ListsTree (folderParts before) xs) (rows : Nat → ReplicaSize.Row)
    {actual : Folders}
    {es : List RawEntry} (tails : List String) (distinct : tails.Nodup)
    (order : es.Perm (listingCut (baseline xs tails) actual x))
    (outside : ∀ y, y ≠ x → actual y = before y)
    (atomic : actual x = none ∨ actual x = some ⟨stageFS.dirs fd,rows⟩)
    (evidence :
      let kept := decide (actual x ≠ none)
      let staged : Folder := ⟨stageFS.dirs fd,rows⟩
      let tree := actual
      let expected := bundle w n attrs (chosen switching kept)
      if Replication.visible switching kept then FolderEvidence tree x staged inner decode expected
      else ∀ old ∈ xs, old.1.val = n → ∀ dir, before old = some dir →
        FolderEvidence tree old dir inner decode expected) :
    let kept := decide (actual x ≠ none)
    let side := chosen switching kept
    let v := MigrationCTL.version w side
    finalFS = postRename ∧ tag = some .SyncParent ∧ state = (g,true) ∧ ∃ target, replica.try_newest decimalProducer ⟨es,none,∅⟩ = ok (.Ok (some target)) ∧
      Runs decimalProducer ⟨es,none,∅⟩ none (pullsNeeded (classifiedEvents none [] es)) (.Ok (some target)) ∧
      (∃ diff storage, ∃ (m : Manifest) (g : Replication.Group Manifest m) (vote : Concrete g)
        (data : Data), readFull vote target.1 diff storage = ok (some data) ∧
        decoded decode target.1.val v.number (some data) = some (attrs side,v)) ∧
      v.value.Valid ∧ Above v last ∧ AG engine (w,switching,recovered side) (guarantee engine last) := by
  exact cleanupCTL h steps hist x alloc five policy next run ((finishEq _ _ _ _ _).mp cleanup)
    attrs decode inner listed rows tails distinct order outside atomic evidence

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
