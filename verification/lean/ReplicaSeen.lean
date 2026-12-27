import ReplicaDirectoryStep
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

variable {S : Type} (table : replica.SeenNumbers S) (view : S → Finset Word)

def InsertsOnce : Prop := ∀ s n, ∃ t,
  table.insert_number s n = ok (decide (n ∉ view s),t) ∧ view t = insert n (view s)

theorem stepLift (law : InsertsOnce table view)
    (s : S) (p : Option Bool) (lock temp dir : Bool) (info : Option Gen) :
    ∃ event t, replica.directory_step table s p lock temp dir info = ok (event,t) ∧
      replica.directory_step seenSet (view s) p lock temp dir info = ok (event,view t) := by
  cases lock <;> cases temp <;> cases dir <;>
    simp [replica.directory_step]
  rcases info with _|⟨n,five,u⟩
  · simp
  obtain ⟨t,run,after⟩ := law s n
  cases p <;> cases five <;> by_cases h : n ∈ view s <;>
    simp [run,seenSet,replica.classify,h,after] <;> split_ifs <;> simp [after]

structure SeenCursor (S : Type) where
  entries : List RawEntry
  policy : Option Bool
  seen : S

def projectCursor (c : SeenCursor S) : DirectoryCursor := ⟨c.entries,c.policy,view c.seen⟩

def seenProducer : folding.Source (SeenCursor S) RustEntry where
  next_item c := match c.entries with
    | [] => ok (none,c)
    | e::es =>
      match e.1 with
      | none => ok (some (.Err 0),{c with entries := es})
      | some bs => do
        let lock := decide (bs = lockBytes)
        let temp := decide (bs.take 9 = privatePrefix)
        let dir := !lock && !temp && e.2
        let ((policy,event),seen) ← replica.directory_step table c.seen c.policy lock temp dir
          (if dir then parseName bs else none)
        let result : RustEntry := match event with
          | none => .Err 0
          | some g => .Ok g
        ok (some result,⟨es,policy,seen⟩)

theorem nextLift (law : InsertsOnce table view) (c : SeenCursor S) :
    ∃ event t, (seenProducer table).next_item c = ok (event,t) ∧
      kernelProducer.next_item (projectCursor view c) = ok (event,projectCursor view t) := by
  rcases c with ⟨_|⟨⟨_|bs,dir⟩,es⟩,p,s⟩
  · exact ⟨none,⟨[],p,s⟩,rfl,rfl⟩
  · exact ⟨some (.Err 0),⟨es,p,s⟩,rfl,rfl⟩
  let lock := decide (bs = lockBytes)
  let temp := decide (bs.take 9 = privatePrefix)
  let isDir := !lock && !temp && dir
  obtain ⟨⟨policy,ev⟩,t,a,b⟩ := stepLift table view law s p lock temp isDir
    (if isDir then parseName bs else none)
  dsimp [isDir,lock,temp] at a b
  refine ⟨some (match ev with | none => .Err 0 | some g => .Ok g),⟨es,policy,t⟩,?_,?_⟩ <;>
    simp only [seenProducer,kernelProducer,kernelProduce,projectCursor,a,b,bind_ok,uncurry] <;> cases ev <;> rfl

theorem readEnd {T : Type} {ops : folding.Source T RustEntry} {s t}
    (eq : ops.next_item s = ok (none,t)) (es : List ScanEvent) :
    Pulls ops s es ↔ es = [] := by
  constructor
  · intro h
    cases h with
    | eof => rfl
    | error next | step next _ => rw [eq] at next; simp at next
  · rintro rfl; exact .eof eq

theorem readError {T : Type} {ops : folding.Source T RustEntry} {s t code}
    (eq : ops.next_item s = ok (some (.Err code),t)) (es : List ScanEvent) :
    Pulls ops s es ↔ es = [.error code] := by
  constructor
  · intro h
    cases h with
    | eof next | step next _ => rw [eq] at next; simp at next
    | error next => rw [eq] at next; simp_all
  · rintro rfl; exact .error eq

theorem readStep {T : Type} {ops : folding.Source T RustEntry} {s t value}
    (eq : ops.next_item s = ok (some (.Ok value),t)) (es : List ScanEvent) :
    Pulls ops s es ↔ ∃ tail, es = .ok value :: tail ∧ Pulls ops t tail := by
  constructor
  · intro h
    cases h with
    | eof next | error next => rw [eq] at next; simp at next
    | step next rest => rw [eq] at next; simp at next; rcases next with ⟨rfl,rfl⟩; exact ⟨_,rfl,rest⟩
  · rintro ⟨_,rfl,trace⟩; exact .step eq trace

theorem pullsIff (law : InsertsOnce table view) (c : SeenCursor S) (es : List ScanEvent) :
    Pulls (seenProducer table) c es ↔ Pulls kernelProducer (projectCursor view c) es := by
  induction es generalizing c with
  | nil =>
    obtain ⟨_|(value|code),t,a,b⟩ := nextLift table view law c
    · rw [readEnd a,readEnd b]
    · rw [readStep a,readStep b]; simp
    · rw [readError a,readError b]
  | cons event es ih =>
    obtain ⟨_|(value|code),t,a,b⟩ := nextLift table view law c
    · rw [readEnd a,readEnd b]
    · rw [readStep a,readStep b]; simp [ih]
    · rw [readError a,readError b]

theorem seenTrace (law : InsertsOnce table view) (es : List RawEntry) (p : Option Bool)
    (seen : List Word) (state : S) (eq : view state = seen.toFinset) :
    Pulls (seenProducer table) ⟨es,p,state⟩ (classifiedEvents p seen es) := by
  rw [pullsIff table view law]
  simpa only [projectCursor,eq] using kernelTrace es p seen

theorem seenRead (law : InsertsOnce table view) (state : S) (empty : view state = ∅)
    (es : List RawEntry) :
    replica.try_newest (seenProducer table) ⟨es,none,state⟩ = readDirectory es := by
  rw [directoryResult]
  exact runsResult _ (pullRuns _ (seenTrace table view law es none [] state (by simpa using empty)) none)

theorem seenOrder (law : InsertsOnce table view) (state : S) (empty : view state = ∅)
    {a b : List RawEntry} (p : a.Perm b) :
    replica.try_newest (seenProducer table) ⟨a,none,state⟩ =
    replica.try_newest (seenProducer table) ⟨b,none,state⟩ := by
  rw [seenRead table view law state empty,seenRead table view law state empty,directoryPerm p]

theorem seenCTL (law : InsertsOnce table view) (state : S) (empty : view state = ∅) {c q w last} (h : History c q (w,pinned,running) last)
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
    ∃ target, replica.try_newest (seenProducer table) ⟨es,none,state⟩ = ok (.Ok (some target)) ∧
      Runs (seenProducer table) ⟨es,none,state⟩ none (pullsNeeded (classifiedEvents none [] es)) (.Ok (some target)) ∧
      (∃ diff storage, ∃ (m : Manifest) (g : Replication.Group Manifest m) (vote : Concrete g)
        (data : Data), readFull vote target.1 diff storage = ok (some data) ∧
        decoded decode target.1.val v.number (some data) = some (attrs side,v)) ∧
      v.value.Valid ∧ Above v last ∧ AG engine (w,switching,recovered side) (guarantee engine last) := by
  exact pullCTL (seenProducer table) h steps prior x fresh items five policy next run attrs decode inner
    listed rows scan unique complete outside atomic (seenTrace table view law es none [] state
      (by simpa using empty)) evidence

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
