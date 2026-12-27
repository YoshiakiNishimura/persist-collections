import ReplicaExplicitCleanup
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

theorem orphanStream (tails : List String) (es : List RawEntry) :
    stream none [] none (tails.map stagedDir ++ es) = stream none [] none es := by
  induction tails with
  | nil => rfl
  | cons s ss ih =>
    have cls : classifyRaw (stagedDir s) = some .staging :=
      renderedClassify (.stage s true)
    simp [stream,cls,ih]

theorem orphanScan (tails : List String) (es fs : List RawEntry)
    (order : fs.Perm (tails.map stagedDir ++ es)) :
    replica.try_newest decimalProducer ⟨fs,none,∅⟩ =
      replica.try_newest decimalProducer ⟨es,none,∅⟩ := by
  rw [decimalProducerEq,kernelOrder order,kernelEq]
  change readDirectory _ = readDirectory _
  rw [directoryResult,directoryResult,eventsStream,eventsStream,orphanStream]

theorem stageTemp (suffixText : String) :
    classifyRaw (stringEntry (".replica-stage-" ++ suffixText) true) = some .staging := by
  rw [show ".replica-stage-" = ".replica-" ++ "stage-" by decide,String.append_assoc]
  exact renderedClassify (.stage _ true)

theorem orphanNext (tails : List String) (es fs : List RawEntry)
    (order : fs.Perm (tails.map stagedDir ++ es)) :
    (do let r ← replica.try_newest decimalProducer ⟨fs,none,∅⟩
        ok (match r with
          | .Ok (some g) => cachedNext g false
          | _ => none)) =
    (do let r ← replica.try_newest decimalProducer ⟨es,none,∅⟩
        ok (match r with
          | .Ok (some g) => cachedNext g false
          | _ => none)) := by
  rw [orphanScan tails es fs order]
  rfl

theorem leftoverCTL {c q w last} (h : History c q (w,pinned,running) last)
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
  obtain ⟨a,b,c,target,scan,_,read,rest⟩ := explicitCleanupCTL h steps hist x alloc
    five policy next run cleanup attrs decode inner listed rows tails distinct order outside atomic evidence
  have result := (orphanScan extras es fs more).trans scan
  refine ⟨a,b,c,target,result,?_,read,rest⟩
  rw [decimalProducerEq] at result ⊢
  have trace := pullRuns kernelProducer (kernelTrace fs none []) none
  have eq := (runsResult kernelProducer trace).symm.trans result
  rw [Result.ok.injEq] at eq
  rw [eq] at trace
  exact trace

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
