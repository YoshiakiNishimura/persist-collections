import ReplicaNoReplace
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

theorem beforeAck {c q w last} (h : History c q (w,pinned,running) last) :
    History c q (w,switching,running) last := by
  have step : ∀ i j, MigrationCTL.advance w i = some j → j ≠ committed →
      History c q (w,i,running) last → History c q (w,j,running) last := by
    intro i j edge ne prior
    have mem : ∀ r, r ∈ (MigrationCTL.protocol w).phases := by
      intro r; cases r <;> simp [MigrationCTL.protocol]
    have t := History.localStep prior (RecoveryCTL.canAdvance (MigrationCTL.protocol w)
      i j (mem i) (mem j) edge)
    have same : ack engine last (w,j,running) = last := by simp [ack,engine,ne]
    rwa [same] at t
  exact step synced switching rfl (by simp) (step validated synced rfl (by simp)
    (step copying validated rfl (by simp) (step pinned copying rfl (by simp) h)))

theorem unknownGates {live fd start s destination after syncStage renamed syncParent good five}
    (steps : AtStage live fd start s)
    (run : replica.publish (barriers
      (publishGates fd s destination after syncStage renamed syncParent) good) () five =
      ok (.Uncertain,())) :
    destination = none ∧ syncStage = true ∧ renamed = true ∧
    (after ≠ some fd ∨ (after = some fd ∧ syncParent = false)) ∧
    ∀ id, live id → s.bytes id = start.bytes id := by
  obtain ⟨empty,done,sync,_,post,safe⟩ := noReplace steps run (by simp)
  refine ⟨empty,sync,done,?_,safe⟩
  by_cases eq : after = some fd
  · exact .inr ⟨eq,by simpa [eq] using post⟩
  · exact .inl eq

theorem unknownRestart {c q w last} (h : History c q (w,pinned,running) last)
    {live fd start s destination after syncStage renamed syncParent good five}
    (steps : AtStage live fd start s)
    (run : replica.publish (barriers
      (publishGates fd s destination after syncStage renamed syncParent) good) () five =
      ok (.Uncertain,())) :
    (after = some fd → syncParent = false) ∧
    (∀ id, live id → s.bytes id = start.bytes id) ∧
    ∀ kept : Bool,
      let side := chosen switching kept
      let v := MigrationCTL.version w side
      Replication.visible switching kept = kept ∧ v.value.Valid ∧ Above v last ∧
      AG engine (w,switching,recovered side) (guarantee engine last) := by
  obtain ⟨_,_,_,reason,safe⟩ := unknownGates steps run
  refine ⟨fun eq => (reason.resolve_left (not_not.mpr eq)).2,safe,?_⟩
  intro kept
  have prior := beforeAck h
  have good := StrategyWrites.bridge engine (erase prior) (chosen switching kept)
    (Replication.allowed switching kept)
  exact ⟨rfl,good.2.1.2.1,restartSafety prior kept⟩

theorem unknownFolderCTL {c q w last} (h : History c q (w,pinned,running) last)
    {live fd initial stageFS destination after syncStage renamed syncParent good}
    (steps : AtStage live fd initial stageFS)
    {n} {xs : List Gen} (prior : Live n xs) (x : Gen) (fresh : x.1.val = n+1)
    (kept : Bool) (items : List (Name (Bool × UnitKind)))
    (order : (cut xs x n switching kept false).Perm (publicEntries items))
    (five : Bool) (uniform : ∀ y ∈ publicEntries items, y.2.1 = five)
    (run : replica.publish (barriers
      (publishGates fd stageFS destination after syncStage renamed syncParent) good) () five =
      ok (.Uncertain,()))
    (attrs : Side → Payload) (decode : Data → Option Replication.Bundle)
    (inner : Payload → Option Manifest)
    {before : Folders} (listed : ListsTree (folderParts before) xs) (rows : Nat → ReplicaSize.Row)
    (evidence :
      let staged : Folder := ⟨stageFS.dirs fd,rows⟩
      let tree := folderCut before x n staged switching kept false
      let expected := bundle w n attrs (chosen switching kept)
      if Replication.visible switching kept then FolderEvidence tree x staged inner decode expected
      else ∀ old ∈ xs, old.1.val = n → ∀ dir, before old = some dir →
        FolderEvidence tree old dir inner decode expected) :
    let staged : Folder := ⟨stageFS.dirs fd,rows⟩
    let ys := publicEntries items
    let side := chosen switching kept
    let v := MigrationCTL.version w side
    (after = some fd → syncParent = false) ∧
    (∀ id, live id → stageFS.bytes id = initial.bytes id) ∧
    inspect Prod.fst none [] items = ok (some ys) ∧
    ∃ target ∈ ys, replica.newest source ys = ok (some target) ∧
      ∃ dir, folderCut before x n staged switching kept false target = some dir ∧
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
  have gates := unknownRestart h steps run
  exact ⟨gates.1,gates.2.1,folderCTL (beforeAck h) prior x fresh kept false items order
    five uniform attrs decode inner listed ⟨stageFS.dirs fd,rows⟩ evidence⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
