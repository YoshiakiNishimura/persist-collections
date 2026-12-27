import ReplicaUnknown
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

def detected (x : Gen) (ys : List Gen) := decide (x ∈ ys)

theorem observedCut {before restart : Folders} {staged : Folder} {x : Gen} {xs ys n}
    (prior : Live n xs) (fresh : x.1.val = n+1)
    (listed : ListsTree (folderParts before) xs)
    (seen : ListsTree (folderParts restart) ys)
    (outside : ∀ y, y ≠ x → restart y = before y)
    (atomic : restart x = none ∨ restart x = some staged) :
    restart = folderCut before x n staged switching (detected x ys) false := by
  have absent : before x = none := by
    by_contra h
    have mem : x ∈ xs := (listed x).mpr (by simpa [folderParts] using h)
    have bound := (ReplicaNamespace.invariant prior).2.1 x mem
    omega
  have hit : x ∈ ys ↔ restart x ≠ none := by simpa [folderParts] using seen x
  funext y
  by_cases same : y = x
  · subst y
    rcases atomic with h|h <;> simp [folderCut,Replication.visible,detected,hit,h,absent]
  · simp only [folderCut,Replication.visible]
    cases detected x ys <;> simp [same,outside y same]

theorem observedOrder {before restart : Folders} {staged : Folder} {x : Gen} {xs ys n five}
    (prior : Live n xs) (fresh : x.1.val = n+1)
    (listed : ListsTree (folderParts before) xs)
    (seen : ListsTree (folderParts restart) ys) (once : ys.Nodup)
    (same : restart = folderCut before x n staged switching (detected x ys) false)
    (policy : ∀ y ∈ xs, y.2.1 = five) (next : x.2.1 = five) :
    (cut xs x n switching (detected x ys) false).Perm ys ∧ ∀ y ∈ ys, y.2.1 = five := by
  have valid := ReplicaNamespace.atCut prior x fresh switching (detected x ys) false
  have nodup := List.Nodup.of_map Prod.fst (ReplicaNamespace.invariant valid).1
  rw [same,projectCut] at seen
  have old := directoryEntries listed x n staged.parts switching (detected x ys) false
  have perm := (List.perm_ext_iff_of_nodup nodup once).mpr
    (fun y => (old y).trans (seen y).symm)
  refine ⟨perm,?_⟩
  intro y hy
  have mem := perm.mem_iff.mpr hy
  unfold cut at mem
  split at mem
  · simp only [reduceCtorEq, false_and, ite_false,List.mem_cons] at mem
    rcases mem with rfl|m
    · exact next
    · exact policy y m
  · exact policy y mem

theorem detectedCTL {c q w last} (h : History c q (w,pinned,running) last)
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
    (seen : ListsTree (folderParts actual) (publicEntries items))
    (once : (publicEntries items).Nodup)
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
    let staged : Folder := ⟨stageFS.dirs fd,rows⟩
    let ys := publicEntries items
    let kept := detected x ys
    let side := chosen switching kept
    let v := MigrationCTL.version w side
    (after = some fd → syncParent = false) ∧
    (∀ id, live id → stageFS.bytes id = initial.bytes id) ∧
    inspect Prod.fst none [] items = ok (some ys) ∧
    ∃ target ∈ ys, replica.newest source ys = ok (some target) ∧
      ∃ dir, actual target = some dir ∧
      (if Replication.visible switching kept then target = x ∧ dir = staged
        else target ∈ xs ∧ before target = some dir) ∧
      ∃ (diff : Bool) (d : Storage) (s : ChainImage) (os : List Word)
        (g : Replication.Group Manifest (fullPlan d.crc s os)) (m : Concrete g)
        (len : Word) (size : Size) (slots : Slots) (f : PairDigest),
        target.2.2 = (if diff then .diff else .log) ∧ m.five = target.2.1 ∧
        g.decode = dec f (name target) inner ∧ len.val = size.val ∧
        slots.val = (dir.rows five).map (ReplicaSize.gated len) ∧
        m.slots = exactSlots size slots ∧
        ReplicaVote.read m = ok (some (fullPlan d.crc s os)) ∧
        readFull m target.1 diff d = ok (some (raw s.current.val)) ∧
        decoded decode target.1.val v.number (some (raw s.current.val)) = some (attrs side,v) ∧
        v.value.Valid ∧ Above v last ∧ AG engine (w,switching,recovered side) (guarantee engine last) := by
  have eq := observedCut prior fresh listed seen outside atomic
  obtain ⟨order,uniform⟩ := observedOrder prior fresh listed seen once eq policy next
  subst actual
  exact unknownFolderCTL h steps prior x fresh _ items order five uniform run attrs decode inner
    listed rows evidence

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
