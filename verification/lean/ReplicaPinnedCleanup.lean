import ReplicaLeftovers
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

-- Enumeration can stop early or skip entries. Lookup changes never redirect child unlinks.
inductive PinnedSweep (fd : DirKey) (s : StageFS) : StageFS → Prop where
  | start : PinnedSweep fd s s
  | rebind {t} (prev : PinnedSweep fd s t) (key : Option DirKey) :
      PinnedSweep fd s {t with named := key}
  | unlink {t} (prev : PinnedSweep fd s t) (path : Nat) :
      PinnedSweep fd s (t.put fd path none)

theorem sweepFrame {fd s t} (sweep : PinnedSweep fd s t) :
    t.bytes = s.bytes ∧ ∀ k, k ≠ fd → t.dirs k = s.dirs k := by
  induction sweep with
  | start => simp
  | rebind _ _ ih => exact ih
  | unlink _ _ ih =>
    exact ⟨ih.1,fun k h => by simpa [StageFS.put,h] using ih.2 k h⟩

-- The second lookup precedes rmdir. Its target can change again.
inductive FinalEntry where
  | missing
  | file
  | symlink
  | directory (key : DirKey) (empty : Bool)

def detachAllowed (fd : DirKey) (checked : Option DirKey) (atCall : FinalEntry) :=
  decide (checked = some fd) && match atCall with
    | .directory _ isEmpty => isEmpty
    | _ => false

theorem detachOnlyEmpty (fd : DirKey) (checked : Option DirKey) (entry : FinalEntry) :
    detachAllowed fd checked entry = true ↔
      checked = some fd ∧ ∃ k, entry = .directory k true := by
  cases entry <;> simp [detachAllowed]

theorem sweepSafety {live fd initial s t} (stage : AtStage live fd initial s)
    (sweep : PinnedSweep fd s t) :
    (∀ id, live id → t.bytes id = initial.bytes id) ∧
    ∀ k, k ≠ fd → t.dirs k = initial.dirs k := by
  obtain ⟨bytes,frame⟩ := sweepFrame sweep
  obtain ⟨priv,dirs⟩ := stageProjection stage
  rw [bytes]
  exact ⟨(privateInvariant priv).2,fun k h => (frame k h).trans (dirs k h)⟩

def linuxFinish (fd : DirKey) (statOK : Bool) (exit : Option replica.Outcome) (s t : StageFS) :=
  if requestsRemoval exit (matchesStage fd statOK s.named) then PinnedSweep fd s t else t = s

theorem linuxFinishSafety {live fd initial s t exit statOK} (stage : AtStage live fd initial s)
    (finish : linuxFinish fd statOK exit s t) :
    (t ≠ s → exit = some .Rejected ∧ s.named = some fd) ∧
    (∀ id, live id → t.bytes id = initial.bytes id) ∧
    ∀ k, k ≠ fd → t.dirs k = initial.dirs k := by
  unfold linuxFinish at finish
  split at finish
  next yes =>
    refine ⟨fun _ => ?_,sweepSafety stage finish⟩
    cases statOK <;> rcases exit with _|(_|_|_) <;> cases e : s.named <;>
      simp [requestsRemoval,matchesStage,e,Prod.ext_iff] at yes ⊢
    grind
  next =>
    subst t
    exact ⟨by simp,sweepSafety stage .start⟩

theorem pinnedCleanupCTL {c q w last} (h : History c q (w,pinned,running) last)
    {live fd initial stageFS destination after syncStage renamed syncParent good}
    (steps : AtStage live fd initial stageFS)
    {n} {xs : List Gen} {g : Gen} (hist : CacheHistory n xs g false) (x : Gen) (alloc : cachedNext g false = some x.1)
    (five : Bool) (policy : ∀ y ∈ xs, y.2.1 = five) (next : x.2.1 = five)
    {state : CacheState} {tag} (run : replica.publish (fileCallbacks x
      (publishGates fd stageFS destination after syncStage renamed syncParent) good) ((g,false),none) five =
      ok (.Uncertain,state,tag))
    {statOK postRename finalFS} (cleanup : linuxFinish fd statOK (some .Uncertain) postRename finalFS)
    (attrs : Side → Payload) (decode : Data → Option Replication.Bundle)
    (inner : Payload → Option Manifest)
    {before : Folders} (listed : ListsTree (folderParts before) xs) (rows : Nat → ReplicaSize.Row)
    {actual : Folders}
    {es : List RawEntry} (tails : List String) (distinct : tails.Nodup)
    (order : es.Perm (listingCut (baseline xs tails) actual x))
    (extras : List String) {fs : List RawEntry} (more : fs.Perm (extras.map stagedDir ++ es))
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
    finalFS = postRename ∧ tag = some .SyncParent ∧ state = (g,true) ∧ ∃ target, replica.try_newest decimalProducer ⟨fs,none,∅⟩ = ok (.Ok (some target)) ∧
      Runs decimalProducer ⟨fs,none,∅⟩ none (pullsNeeded (classifiedEvents none [] fs)) (.Ok (some target)) ∧
      (∃ diff storage, ∃ (m : Manifest) (g : Replication.Group Manifest m) (vote : Concrete g)
        (data : Data), readFull vote target.1 diff storage = ok (some data) ∧
        decoded decode target.1.val v.number (some data) = some (attrs side,v)) ∧
      v.value.Valid ∧ Above v last ∧ AG engine (w,switching,recovered side) (guarantee engine last) := by
  exact leftoverCTL h steps hist x alloc five policy next run
    (heldOK := true) (show ExplicitCleanup fd (some .Uncertain) true postRename finalFS from
      by simpa [linuxFinish,ExplicitCleanup,requestsRemoval] using cleanup)
    attrs decode inner listed rows tails distinct order extras more outside atomic evidence

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
