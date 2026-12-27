import ReplicaScanEvents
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

open MigrationCTL.Phase

def rustEvent {E A : Type} : Except E A → core.result.Result A E
  | .error e => .Err e
  | .ok a => .Ok a

theorem newestStep {T : Type} (best : Option (Entry T)) (entry : Entry T) :
    replica.Newest.Insts.Persist_collections_proof_kernelFoldingStepPairU64TOptionPairU64T.apply
      () best entry = ok (ReplicaStorage.choose best entry) := by
  rcases best with _|⟨i,y⟩ <;> rcases entry with ⟨j,x⟩
  · rfl
  · change (if i ≥ j then ok (some (i,y)) else ok (some (j,x))) = _
    by_cases h : i.val ≥ j.val <;> simp [ReplicaStorage.choose,h]

theorem tryLoop (events : List ScanEvent) (best : Option Gen) :
    replica.try_newest_loop source (events.map rustEvent) best =
      ok (rustEvent (scanEvents best events)) := by
  induction events generalizing best with
  | nil =>
    unfold replica.try_newest_loop
    rw [loop]
    simp [replica.try_newest_loop.body,source,scanEvents,rustEvent]
  | cons e es ih =>
    unfold replica.try_newest_loop
    rw [loop]
    rcases e with code|(_|g)
    · simp [replica.try_newest_loop.body,source,scanEvents,rustEvent]
    · simp [replica.try_newest_loop.body,source,scanEvents,rustEvent]
      exact ih best
    · have step : replica.try_newest_loop.body source
          (rustEvent (.ok (some g) : ScanEvent)::es.map rustEvent) best =
          ok (ControlFlow.cont (es.map rustEvent,ReplicaStorage.choose best g)) := by
        simp [replica.try_newest_loop.body,source,rustEvent,newestStep]
      simp only [List.map_cons,step,bind_ok]
      exact ih _

theorem tryFirstFailure (prior : List (Option Gen)) (code : Nat) (later : List ScanEvent) :
    replica.try_newest source ((prior.map Except.ok ++ Except.error code :: later).map rustEvent) =
      ok (.Err code) := by
  rw [replica.try_newest,tryLoop,firstFailure]
  rfl

theorem tryClean (entries : List (Option Gen)) :
    ∃ out, replica.newest source (entries.filterMap id) = ok out ∧
      replica.try_newest source ((entries.map Except.ok : List ScanEvent).map rustEvent) =
        ok (.Ok out) := by
  obtain ⟨out,old,fresh⟩ := cleanNewest entries
  refine ⟨out,old,?_⟩
  rw [replica.try_newest,tryLoop,fresh]
  rfl

theorem tryStream (es : List RawEntry) :
    replica.try_newest source ((classifiedEvents none [] es).map rustEvent) =
      ok (match stream none [] none es with
        | none => .Err 0
        | some result => .Ok result) := by
  rw [replica.try_newest,tryLoop,eventsStream]
  cases stream none [] none es <;> rfl

theorem tryNewestCTL {c q w last} (h : History c q (w,pinned,running) last)
    {live fd initial stageFS destination after syncStage renamed syncParent good}
    (steps : AtStage live fd initial stageFS)
    {n} {xs : List Gen} (prior : Live n xs) (x : Gen) (fresh : x.1.val = n+1)
    (items : List (Name (Bool × UnitKind)))
    (five : Bool) (policy : ∀ y ∈ xs, y.2.1 = five) (next : x.2.1 = five)
    (run : replica.publish (barriers
      (publishGates fd stageFS destination after syncStage renamed syncParent) good) () five =
      ok (.Uncertain,()))
    (attrs : Side → Payload) (decode : Data → Option Replication.Bundle)
    (inner : Payload → Option Manifest)
    {before : Folders} (listed : ListsTree (folderParts before) xs) (rows : Nat → ReplicaSize.Row)
    {actual : Folders}
    {es : List RawEntry} (scan : es.mapM classifyRaw = some items)
    (unique : (es.map Prod.fst).Nodup)
    (complete : ∀ y : Gen, ((some (name y),true) ∈ es ∧ y.1.val ≠ 0) ↔ actual y ≠ none)
    (outside : ∀ y, y ≠ x → actual y = before y)
    (atomic : actual x = none ∨ actual x = some ⟨stageFS.dirs fd,rows⟩)
    (evidence :
      let kept := detected x (publicEntries items)
      let staged : Folder := ⟨stageFS.dirs fd,rows⟩
      let tree := actual
      let expected := bundle w n attrs (chosen switching kept)
      if Replication.visible switching kept then FolderEvidence tree x staged inner decode expected
      else ∀ old ∈ xs, old.1.val = n → ∀ dir, before old = some dir →
        FolderEvidence tree old dir inner decode expected) :
    let kept := detected x (publicEntries items)
    let side := chosen switching kept
    let v := MigrationCTL.version w side
    ∃ target, replica.try_newest source ((classifiedEvents none [] es).map rustEvent) = ok (.Ok (some target)) ∧
      (∃ diff storage, ∃ (m : Manifest) (g : Replication.Group Manifest m) (vote : Concrete g)
        (data : Data), readFull vote target.1 diff storage = ok (some data) ∧
        decoded decode target.1.val v.number (some data) = some (attrs side,v)) ∧
      v.value.Valid ∧ Above v last ∧ AG engine (w,switching,recovered side) (guarantee engine last) := by
  obtain ⟨target,runScan,safe⟩ := eventsCTL h steps prior x fresh items five policy next run
    attrs decode inner listed rows scan unique complete outside atomic evidence
  refine ⟨target,?_,safe⟩
  rw [replica.try_newest,tryLoop,runScan]
  rfl

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
