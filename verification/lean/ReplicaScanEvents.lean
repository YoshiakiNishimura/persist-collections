import ReplicaStream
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

abbrev ScanEvent := Except Nat (Option Gen)

def scanEvents : Option Gen → List ScanEvent → ScanEvent
  | best, [] => .ok best
  | _, .error code :: _ => .error code
  | best, .ok none :: rest => scanEvents best rest
  | best, .ok (some g) :: rest => scanEvents (ReplicaStorage.choose best g) rest

theorem firstFailure (prior : List (Option Gen)) (code : Nat) (later : List ScanEvent)
    (best : Option Gen) :
    scanEvents best (prior.map Except.ok ++ .error code :: later) = .error code := by
  induction prior generalizing best with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [scanEvents,ih]

theorem cleanEvents (entries : List (Option Gen)) (best : Option Gen) :
    scanEvents best (entries.map Except.ok) =
      .ok ((entries.filterMap id).foldl ReplicaStorage.choose best) := by
  induction entries generalizing best with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [scanEvents,ih]

theorem cleanNewest (entries : List (Option Gen)) :
    ∃ out, replica.newest source (entries.filterMap id) = ok out ∧
      scanEvents none (entries.map Except.ok) = .ok out :=
  ⟨_,ReplicaStorage.newest _,cleanEvents entries none⟩

def classifiedEvents : Option Bool → List Word → List RawEntry → List ScanEvent
  | _,_,[] => []
  | policy,seen,e::es =>
    match classifyRaw e with
    | none => [.error 0]
    | some .lock | some .staging => .ok none :: classifiedEvents policy seen es
    | some (.generation g) =>
      if replica.classify false false true true
          (decide (policy = none ∨ policy = some g.2.1)) (decide (g.1 ∉ seen)) = ok .Admit
      then .ok (some g) :: classifiedEvents (some g.2.1) (g.1::seen) es
      else [.error 0]

theorem eventsStream (es : List RawEntry) (policy seen best) :
    scanEvents best (classifiedEvents policy seen es) =
      match stream policy seen best es with
      | none => .error 0
      | some result => .ok result := by
  induction es generalizing policy seen best with
  | nil => rfl
  | cons e es ih =>
    rw [classifiedEvents,stream]
    cases classifyRaw e with
    | none => rfl
    | some x =>
      cases x with
      | lock | staging => exact ih policy seen best
      | generation g =>
        simp only
        split <;> first | rfl | apply ih

theorem transferScan {es : List RawEntry} {P : Gen → Prop}
    (safe : ∃ target, stream none [] none es = some (some target) ∧ P target) :
    ∃ target, scanEvents none (classifiedEvents none [] es) = .ok (some target) ∧ P target := by
  obtain ⟨target,winner,post⟩ := safe
  exact ⟨target,by rw [eventsStream,winner],post⟩

theorem eventsCTL {c q w last} (h : History c q (w,pinned,running) last)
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
    ∃ target, scanEvents none (classifiedEvents none [] es) = .ok (some target) ∧
      (∃ diff storage, ∃ (m : Manifest) (g : Replication.Group Manifest m) (vote : Concrete g)
        (data : Data), readFull vote target.1 diff storage = ok (some data) ∧
        decoded decode target.1.val v.number (some data) = some (attrs side,v)) ∧
      v.value.Valid ∧ Above v last ∧ AG engine (w,switching,recovered side) (guarantee engine last) := by
  apply transferScan
  exact streamCTL h steps prior x fresh items five policy next run attrs decode inner
    listed rows scan unique complete outside atomic evidence

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
