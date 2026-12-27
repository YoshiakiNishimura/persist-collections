import ReplicaMetadata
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

def seenSet : replica.SeenNumbers (Finset Word) where
  insert_number seen n := ok (decide (n ∉ seen),insert n seen)

def kernelProduce (e : RawEntry) (s : DirectoryCursor) : Result (Option RustEntry × DirectoryCursor) :=
  match e.1 with
  | none => ok (some (.Err 0),s)
  | some bs => do
    let lock := decide (bs = lockBytes)
    let temp := decide (bs.take 9 = privatePrefix)
    let dir := !lock && !temp && e.2
    let info := if dir then parseName bs else none
    let ((policy,event),seen) ← replica.directory_step seenSet s.seen s.policy lock temp dir info
    let result : RustEntry := match event with
      | none => .Err 0
      | some value => .Ok value
    ok (some result,{s with policy,seen})

theorem stepEq (e : RawEntry) (s : DirectoryCursor) : kernelProduce e s = produce e s := by
  rcases e with ⟨_|bs,dir⟩
  · rfl
  rcases s with ⟨es,p,seen⟩
  simp only [kernelProduce,produce]
  cases decide (bs = lockBytes) with
  | true => simp [replica.directory_step,replica.classify]
  | false =>
    cases decide (bs.take 9 = privatePrefix) with
    | true => simp [replica.directory_step,replica.classify]
    | false =>
      cases dir with
      | false => simp [replica.directory_step,replica.classify]
      | true =>
        cases parseName bs with
        | none => simp [replica.directory_step,replica.classify]
        | some g =>
          rcases g with ⟨n,five,u⟩
          cases p <;> cases five <;>
            simp [replica.directory_step,seenSet,replica.classify] <;>
            split_ifs <;> simp_all

def kernelProducer : folding.Source DirectoryCursor RustEntry where
  next_item s := match s.entries with
    | [] => ok (none,s)
    | e::es => kernelProduce e {s with entries := es}

theorem kernelEq : kernelProducer = producer := by
  have fn : kernelProduce = produce := funext fun e => funext (stepEq e)
  unfold kernelProducer producer
  congr 1
  funext s
  cases h : s.entries <;> simp [fn]

theorem admittedStep {seen policy lock temp dir info policy' seen' g}
    (run : replica.directory_step (T := UnitKind) seenSet seen policy lock temp dir info =
      ok ((policy',some (some g)),seen')) :
    lock = false ∧ temp = false ∧ dir = true ∧ info = some g ∧
    g.1 ∉ seen ∧ (policy = none ∨ policy = some g.2.1) ∧
    policy' = some g.2.1 ∧ seen' = insert g.1 seen := by
  cases lock <;> cases temp <;> cases dir <;>
    simp [replica.directory_step] at run
  rcases info with _|⟨n,five,u⟩
  · simp at run
  cases policy <;> cases five <;>
    simp [seenSet,replica.classify] at run <;>
    split_ifs at run <;> simp_all
  all_goals rcases run with ⟨rfl,rfl,rfl⟩; simp_all

theorem kernelTrace (es : List RawEntry) (p : Option Bool) (seen : List Word) :
    Pulls kernelProducer ⟨es,p,seen.toFinset⟩ (classifiedEvents p seen es) := by
  rw [kernelEq]
  exact producerTrace es p seen

theorem kernelOrder {a b : List RawEntry} (p : a.Perm b) :
    replica.try_newest kernelProducer ⟨a,none,∅⟩ =
      replica.try_newest kernelProducer ⟨b,none,∅⟩ := by
  rw [kernelEq]
  exact directoryPerm p

theorem kernelDirectoryCTL {c q w last} (h : History c q (w,pinned,running) last)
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
    ∃ target, replica.try_newest kernelProducer ⟨es,none,∅⟩ = ok (.Ok (some target)) ∧
      Runs kernelProducer ⟨es,none,∅⟩ none (pullsNeeded (classifiedEvents none [] es)) (.Ok (some target)) ∧
      (∃ diff storage, ∃ (m : Manifest) (g : Replication.Group Manifest m) (vote : Concrete g)
        (data : Data), readFull vote target.1 diff storage = ok (some data) ∧
        decoded decode target.1.val v.number (some data) = some (attrs side,v)) ∧
      v.value.Valid ∧ Above v last ∧ AG engine (w,switching,recovered side) (guarantee engine last) := by
  exact pullCTL kernelProducer h steps prior x fresh items five policy next run attrs decode inner
    listed rows scan unique complete outside atomic (kernelTrace es none []) evidence

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
