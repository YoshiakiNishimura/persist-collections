import ReplicaBarrierError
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

def matchesStage (fd : DirKey) (heldOK : Bool) (named : Option DirKey) : Option Bool := do
  if !heldOK then none else
    let key ← named
    some (decide (fd.1 = key.1 ∧ fd.2 = key.2))

def keepStage (r : replica.Outcome) (check : Option Bool) : Bool :=
  match r with
  | .Rejected => !(check.getD false)
  | _ => true

theorem cleanupGuard (fd : DirKey) (heldOK : Bool) (named : Option DirKey) (r : replica.Outcome) :
    keepStage r (matchesStage fd heldOK named) = false ↔
      r = .Rejected ∧ heldOK = true ∧ named = some fd := by
  cases r <;> cases heldOK <;> cases named <;> simp [keepStage,matchesStage,Prod.ext_iff]
  grind

-- A cleanup may stop after any number of unlinks, including zero.
inductive Unlinks (fd : DirKey) (s : StageFS) : StageFS → Prop where
  | start : Unlinks fd s s
  | child {t} (prior : Unlinks fd s t) (path : Nat) :
      Unlinks fd s (t.put fd path none)
  | detach {t} (prior : Unlinks fd s t) (empty : t.dirs fd = fun _ => none) :
      Unlinks fd s {t with named := none}

theorem cleanupProjection {live fd initial s t} (stage : AtStage live fd initial s)
    (steps : Unlinks fd s t) : AtStage live fd initial t := by
  induction steps with
  | start => exact stage
  | child _ path ih => exact .remove (path := path) ih
  | detach _ _ ih => exact .move ih none

def CleanupRun (fd : DirKey) (r : replica.Outcome) (heldOK : Bool) (s t : StageFS) :=
  if keepStage r (matchesStage fd heldOK s.named) then t = s else Unlinks fd s t

theorem cleanupSafety {live fd initial s t heldOK} (stage : AtStage live fd initial s)
    {g x : Gen} {other good five r state tag}
    (run : replica.publish (fileCallbacks x other good) ((g,false),none) five = ok (r,state,tag))
    (cleanup : CleanupRun fd r heldOK s t) :
    (t ≠ s → r = .Rejected ∧ state = (g,false) ∧ heldOK = true ∧ s.named = some fd) ∧
    (∀ id, live id → t.bytes id = initial.bytes id) ∧
    ∀ key, key ≠ fd → t.dirs key = initial.dirs key := by
  unfold CleanupRun at cleanup
  have continued : AtStage live fd initial t := by
    split at cleanup
    · rwa [cleanup]
    · exact cleanupProjection stage cleanup
  obtain ⟨priv,otherDirs⟩ := stageProjection continued
  refine ⟨?_,(privateInvariant priv).2,otherDirs⟩
  intro changed
  split at cleanup
  · exact (changed cleanup).elim
  next h =>
    obtain ⟨rejected,held,named⟩ := (cleanupGuard _ _ _ _).mp (by simpa using h)
    have eq := (callbackReturn run).2.2.2
    exact ⟨rejected,by rw [eq,rejected]; rfl,held,named⟩

theorem cleanupCTL {c q w last} (h : History c q (w,pinned,running) last)
    {live fd initial stageFS destination after syncStage renamed syncParent good}
    (steps : AtStage live fd initial stageFS)
    {n} {xs : List Gen} {g : Gen} (hist : CacheHistory n xs g false) (x : Gen) (alloc : cachedNext g false = some x.1)
    (five : Bool) (policy : ∀ y ∈ xs, y.2.1 = five) (next : x.2.1 = five)
    {state : CacheState} {tag} (run : replica.publish (fileCallbacks x
      (publishGates fd stageFS destination after syncStage renamed syncParent) good) ((g,false),none) five =
      ok (.Uncertain,state,tag))
    {heldOK postRename finalFS} (cleanup : CleanupRun fd .Uncertain heldOK postRename finalFS)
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
  have err := (callbackReturn run).2.1.mpr rfl
  exact ⟨by simpa [CleanupRun,keepStage] using cleanup,err,
    barrierCacheCTL h steps hist x alloc five policy next (callbackSpec run).1 attrs decode inner
      listed rows tails distinct order outside atomic evidence⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
