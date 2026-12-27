import ReplicaSweepLoop
import ReplicaFinalDetach
import ReplicaRetireRecovery
import ReplicaStatKernel
import ReplicaMetadata
import ReplicaLatchStep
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
namespace HeldRoot

def finishCheck (held : StatId) (exit : Option replica.Outcome)
    (first : Option StatId) : Result Bool :=
  match exit, first with
  | some .Rejected, some entry => replica.same_object held entry
  | _, _ => ok false

theorem finishCheckEq (held : StatId) (exit : Option replica.Outcome)
    (first : Option StatId) :
    finishCheck held exit first =
      ok (requestsRemoval exit (matchesStage (key held) true (first.map key))) := by
  rcases exit with _|(_|_|_) <;> cases first <;>
    simp [finishCheck,statEq,requestsRemoval,matchesStage,Prod.ext_iff]

-- A successful final lookup does not fix the binding at rmdir. The OS can
-- remove only an empty directory. Failed lookups and crashes can stop early.
def finishExec (held : StatId) (exit : Option replica.Outcome)
    (first : Option StatId) (s : StageFS) (path : Payload → Nat) (events : List SweepEvent)
    (second : Option StatId) (effect : Option DirKey) : Result (Option DirKey × StageFS) := do
  let requested ← finishCheck held exit first
  if requested then
    let (done,t) ← sweepLoop (key held) path s events
    let verified ← lastCheck held done second
    match effect with
    | some k =>
      if verified && decide (t.dirs k = fun _ => none) then
        ok (some k,{t with named := none})
      else ok (none,t)
    | none => ok (none,t)
  else ok (none,s)

theorem finishExecution {held first} {s : StageFS} (binding : s.named = Option.map key first)
    (exit : Option replica.Outcome) (path : Payload → Nat) (events : List SweepEvent)
    (second : Option StatId) (effect : Option DirKey) :
    ∃ removed t, finishExec held exit first s path events second effect = ok (removed,t) ∧
      FinishTrace (key held) true exit s removed t := by
  rw [finishExec,finishCheckEq,← binding]
  simp only [bind_ok]
  split
  next request =>
    obtain ⟨done,t,run,steps⟩ := sweepTotal (fd := key held) (s := s) .start path events
    have stop : FinishTrace (key held) true exit s none t :=
      .stop (by simpa [linuxFinish,request] using steps)
    rw [run]
    cases done <;> cases second <;> cases effect <;>
      simp [lastCheck,statEq] <;> try exact stop
    split
    next pass =>
      obtain ⟨same,vacant⟩ := pass
      exact ⟨_,_,rfl,.removed request (.rebind steps (some (key held))) rfl _ vacant⟩
    next => exact ⟨_,_,rfl,stop⟩
  next denied =>
    exact ⟨_,_,rfl,.stop (by simp [linuxFinish,denied])⟩


theorem finishPreserves {held first} {s : StageFS} (binding : s.named = Option.map key first)
    {live initial} (stage : AtStage live (key held) initial s)
    (exit : Option replica.Outcome) (path : Payload → Nat) (events : List SweepEvent)
    (second : Option StatId) (effect : Option DirKey) :
    ∃ removed t, finishExec held exit first s path events second effect = ok (removed,t) ∧
      linuxFinish (key held) true exit s t ∧
      (removed ≠ none → exit = some .Rejected ∧ s.named = some (key held)) ∧
      (∀ id, live id → t.bytes id = initial.bytes id) ∧
      ∀ k, k ≠ key held → t.dirs k = initial.dirs k := by
  obtain ⟨removed,t,run,trace⟩ := finishExecution binding exit path events second effect
  obtain ⟨guard,safe⟩ := finishFrame stage trace
  exact ⟨removed,t,run,finishRefines trace,fun h => ⟨(guard h).1,(guard h).2.2⟩,safe⟩

theorem untouchedExit (held : StatId) (first : Option StatId) (s : StageFS)
    (exit : Option replica.Outcome) (notRejected : exit ≠ some .Rejected)
    (path : Payload → Nat) (events : List SweepEvent)
    (second : Option StatId) (effect : Option DirKey) :
    finishExec held exit first s path events second effect = ok (none,s) := by
  rcases exit with _|(_|_|_) <;> simp_all [finishExec,finishCheck]

theorem uncertainFinishCTL {c q w last} (h : History c q (w,pinned,running) last)
    {held : StatId} {live initial stageFS destination after syncStage renamed syncParent good}
    (steps : AtStage live (key held) initial stageFS)
    {n} {xs : List Gen} {g : Gen} (hist : CacheHistory n xs g false) (x : Gen) (alloc : cachedNext g false = some x.1)
    (five : Bool) (policy : ∀ y ∈ xs, y.2.1 = five) (next : x.2.1 = five)
    {state : CacheState} {tag} (run : replica.publish (fileCallbacks x
      (publishGates (key held) stageFS destination after syncStage renamed syncParent) good) ((g,false),none) five =
      ok (.Uncertain,state,tag))
    (postRename : StageFS) (first second : Option StatId)
    (path : Payload → Nat) (events : List SweepEvent) (effect : Option DirKey)
    (attrs : Side → Payload) (decode : Data → Option Replication.Bundle)
    (inner : Payload → Option Manifest)
    {before : Folders} (listed : ListsTree (folderParts before) xs) (rows : Nat → ReplicaSize.Row)
    {actual : Folders}
    {es : List RawEntry} (tails : List String) (distinct : tails.Nodup)
    (order : es.Perm (listingCut (baseline xs tails) actual x))
    (extras : List String) {fs : List RawEntry} (more : fs.Perm (extras.map stagedDir ++ es))
    (outside : ∀ y, y ≠ x → actual y = before y)
    (atomic : actual x = none ∨ actual x = some ⟨stageFS.dirs (key held),rows⟩)
    (evidence :
      let kept := decide (actual x ≠ none)
      let staged : Folder := ⟨stageFS.dirs (key held),rows⟩
      let tree := actual
      let expected := bundle w n attrs (chosen switching kept)
      if Replication.visible switching kept then FolderEvidence tree x staged inner decode expected
      else ∀ old ∈ xs, old.1.val = n → ∀ dir, before old = some dir →
        FolderEvidence tree old dir inner decode expected) :
    let kept := decide (actual x ≠ none)
    let side := chosen switching kept
    let v := MigrationCTL.version w side
    finishExec held (some .Uncertain) first postRename path events second effect = ok (none,postRename) ∧ tag = some .SyncParent ∧ state = (g,true) ∧ ∃ target, replica.try_newest decimalProducer ⟨fs,none,∅⟩ = ok (.Ok (some target)) ∧
      Runs decimalProducer ⟨fs,none,∅⟩ none (pullsNeeded (classifiedEvents none [] fs)) (.Ok (some target)) ∧
      (∃ diff storage, ∃ (m : Manifest) (g : Replication.Group Manifest m) (vote : Concrete g)
        (data : Data), readFull vote target.1 diff storage = ok (some data) ∧
        decoded decode target.1.val v.number (some data) = some (attrs side,v)) ∧
      v.value.Valid ∧ Above v last ∧ AG engine (w,switching,recovered side) (guarantee engine last) := by
  have noCleanup : linuxFinish (key held) true (some .Uncertain) postRename postRename := by
    simp [linuxFinish,requestsRemoval]
  have proof := pinnedCleanupCTL h steps hist x alloc five policy next run noCleanup attrs
    decode inner listed rows tails distinct order extras more outside atomic evidence
  exact ⟨untouchedExit held first postRename _ (by simp) path events second effect,proof.2⟩

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
