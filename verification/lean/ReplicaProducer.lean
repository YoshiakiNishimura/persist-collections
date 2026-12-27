import ReplicaPulls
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

structure DirectoryCursor where
  entries : List RawEntry
  policy : Option Bool
  seen : Finset Word

def produce (e : RawEntry) (s : DirectoryCursor) : Result (Option RustEntry × DirectoryCursor) :=
  match e.1 with
  | none => ok (some (.Err 0),s)
  | some bs => do
    let lock := decide (bs = lockBytes)
    let temp := decide (bs.take 9 = privatePrefix)
    let dir := !lock && !temp && e.2
    let info := if dir then parseName bs else none
    let same := info.any fun g => decide (s.policy = none ∨ s.policy = some g.2.1)
    let unique := info.any fun g => decide (g.1 ∉ s.seen)
    let seen := match info with
      | none => s.seen
      | some g => insert g.1 s.seen
    let next := {s with seen}
    let action ← replica.classify lock temp dir info.isSome same unique
    match action, info with
    | .Skip,_ => ok (some (.Ok none),next)
    | .Admit,some g => ok (some (.Ok (some g)),{next with policy := some g.2.1})
    | _,_ => ok (some (.Err 0),next)

def producer : folding.Source DirectoryCursor RustEntry where
  next_item s := match s.entries with
    | [] => ok (none,s)
    | e::es => produce e {s with entries := es}

theorem producerTrace (es : List RawEntry) (p : Option Bool) (seen : List Word) :
    Pulls producer ⟨es,p,seen.toFinset⟩ (classifiedEvents p seen es) := by
  induction es generalizing p seen with
  | nil => exact .eof (t := ⟨[],p,seen.toFinset⟩) rfl
  | cons e es ih =>
    rw [classifiedEvents]
    rcases e with ⟨_|bs,dir⟩
    · exact .error (t := ⟨es,p,seen.toFinset⟩) rfl
    by_cases lock : bs = lockBytes
    · simp [classifyRaw,lock]
      exact .step (by simp [producer,produce,replica.classify]) (ih p seen)
    by_cases temp : bs.take 9 = privatePrefix
    · simp [classifyRaw,lock,temp]
      exact .step (by simp [producer,produce,lock,temp,replica.classify]) (ih p seen)
    cases dir with
    | false =>
      simp [classifyRaw,lock,temp]
      exact .error (t := ⟨es,p,seen.toFinset⟩) (by simp [producer,produce,lock,temp,replica.classify])
    | true =>
      cases h : parseName bs with
      | none =>
        simp [classifyRaw,lock,temp,h]
        exact .error (t := ⟨es,p,seen.toFinset⟩) (by simp [producer,produce,lock,temp,h,replica.classify])
      | some g =>
        simp [classifyRaw,lock,temp,h]
        by_cases pol : p = none ∨ p = some g.2.1
        · by_cases dup : g.1 ∈ seen
          · simp [replica.classify,pol,dup]
            exact .error (t := ⟨es,p,insert g.1 seen.toFinset⟩)
              (by simp [producer,produce,lock,temp,h,replica.classify,pol,dup])
          · simp [replica.classify,pol,dup]
            exact .step (by simp [producer,produce,lock,temp,h,replica.classify,pol,dup])
              (ih (some g.2.1) (g.1::seen))
        · simp [replica.classify,pol]
          exact .error (t := ⟨es,p,insert g.1 seen.toFinset⟩)
            (by simp [producer,produce,lock,temp,h,replica.classify,pol])

def readDirectory (es : List RawEntry) := replica.try_newest producer ⟨es,none,∅⟩

theorem directoryResult (es : List RawEntry) :
    readDirectory es = ok (rustEvent (scanEvents none (classifiedEvents none [] es))) :=
  runsResult producer (pullRuns producer (producerTrace es none []) none)

theorem producerCTL {c q w last} (h : History c q (w,pinned,running) last)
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
    ∃ target, replica.try_newest producer ⟨es,none,∅⟩ = ok (.Ok (some target)) ∧
      Runs producer ⟨es,none,∅⟩ none (pullsNeeded (classifiedEvents none [] es)) (.Ok (some target)) ∧
      (∃ diff storage, ∃ (m : Manifest) (g : Replication.Group Manifest m) (vote : Concrete g)
        (data : Data), readFull vote target.1 diff storage = ok (some data) ∧
        decoded decode target.1.val v.number (some data) = some (attrs side,v)) ∧
      v.value.Valid ∧ Above v last ∧ AG engine (w,switching,recovered side) (guarantee engine last) := by
  exact pullCTL producer h steps prior x fresh items five policy next run attrs decode inner
    listed rows scan unique complete outside atomic (producerTrace es none []) evidence

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
