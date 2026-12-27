import ReplicaParse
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

abbrev RawEntry := Option Payload × Bool
abbrev ItemName := Name (Bool × UnitKind)
def lockBytes : Payload := [114,101,112,108,105,99,97,115,46,108,111,99,107]
def privatePrefix : Payload := [46,114,101,112,108,105,99,97,45]

def classifyRaw : RawEntry → Option ItemName
  | (none,_) => none
  | (some bs,dir) =>
    if bs = lockBytes then some .lock
    else if bs.take 9 = privatePrefix then some .staging
    else if dir then (parseName bs).map Name.generation else none

theorem rawKinds (bs : Payload) (dir : Bool) :
    (classifyRaw (some bs,dir) = some .lock ↔ bs = lockBytes) ∧
    (classifyRaw (some bs,dir) = some .staging ↔ bs.take 9 = privatePrefix) := by
  by_cases eq : bs = lockBytes
  · subst bs; simp [classifyRaw,lockBytes,privatePrefix]
  simp [classifyRaw,eq]
  split_ifs <;> cases parseName bs <;> simp_all

theorem rawGeneration (e : RawEntry) (g : Gen) :
    classifyRaw e = some (.generation g) ↔ e = (some (name g),true) ∧ g.1.val ≠ 0 := by
  rcases e with ⟨_|bs,dir⟩
  · simp [classifyRaw]
  have a : name g ≠ lockBytes := by simp [name,fixed,lockBytes]
  have b : (name g).take 9 ≠ privatePrefix := by simp [name,fixed,privatePrefix]
  constructor
  · simp only [classifyRaw]
    split_ifs <;> simp [Option.map_eq_some_iff,parseIff]; grind
  · rintro ⟨eq,nz⟩
    cases eq
    simp [classifyRaw,a,b,parseCanonical g nz]

theorem rawMember {es : List RawEntry} {items : List ItemName}
    (scan : es.mapM classifyRaw = some items) (g : Gen) :
    g ∈ publicEntries items ↔ (some (name g),true) ∈ es ∧ g.1.val ≠ 0 := by
  induction es generalizing items with
  | nil => simp at scan; subst items; simp [publicEntries]
  | cons e es ih =>
    cases one : classifyRaw e with
    | none => simp [List.mapM_cons,one] at scan
    | some x =>
      cases rest : es.mapM classifyRaw with
      | none => simp [List.mapM_cons,one,rest] at scan
      | some xs =>
        simp [List.mapM_cons,one,rest] at scan
        subst items
        have head := rawGeneration e g
        rw [one] at head
        cases x <;> simp [publicEntries,ih rest] <;> grind

theorem rawUnique {es : List RawEntry} {items : List ItemName}
    (scan : es.mapM classifyRaw = some items) (unique : (es.map Prod.fst).Nodup) :
    (publicEntries items).Nodup := by
  induction es generalizing items with
  | nil => simp at scan; subst items; simp [publicEntries]
  | cons e es ih =>
    rw [List.map_cons,List.nodup_cons] at unique
    cases one : classifyRaw e with
    | none => simp [List.mapM_cons,one] at scan
    | some x =>
      cases rest : es.mapM classifyRaw with
      | none => simp [List.mapM_cons,one,rest] at scan
      | some xs =>
        simp [List.mapM_cons,one,rest] at scan
        subst items
        have tail := ih rest unique.2
        cases x with
        | lock | staging => exact tail
        | generation g =>
          rw [publicEntries,List.nodup_cons]
          refine ⟨fun h => unique.1 (List.mem_map.mpr ⟨_,((rawMember rest g).mp h).1,?_⟩),tail⟩
          rw [((rawGeneration e g).mp one).1]

theorem rawNamesCTL {c q w last} (h : History c q (w,pinned,running) last)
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
  have seen : ListsTree (folderParts actual) (publicEntries items) := by
    intro y
    rw [rawMember scan,complete]
    simp [folderParts]
  exact detectedCTL h steps prior x fresh items five policy next run attrs decode inner
    listed rows seen (rawUnique scan unique) outside atomic evidence

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
