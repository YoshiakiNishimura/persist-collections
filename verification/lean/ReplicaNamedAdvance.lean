import ReplicaNamedPrior
import ReplicaBlockCTL
import ReplicaBlockNames
import ReplicaFolderIO
import ReplicaAssembly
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
namespace HeldRoot

theorem guardedFromSteps {diff fresh t} {p : PriorImage} {os : List Word}
    {xs : List DiskEdit} {dest : Storage} {live} {paths : PartPaths live} {start final}
    (size : (retained p).length = os.length)
    (items : xs.map toEdit = entries t)
    (writer : Writer diff fresh t (originsAt fresh p os 0 xs))
    (steps : PartSteps paths dest fresh p os 0 xs start final) :
    ∃ rows, replica.emit_edits source (editSink (guardedStep dest fresh p os)) xs [] =
      ok (.Ok (),rows) ∧ writeEdits dest 0 (originsAt fresh p os 0 xs) (entries t) = some rows := by
  obtain ⟨rows,writes⟩ := writesFromSteps steps
  rw [items] at writes
  refine ⟨rows,?_,writes⟩
  rw [guardedStepSpec,emitEdits,positionSequence dest fresh (retained p) os size
    xs [] (originsAt fresh p os 0 xs) (by simp [originsAtSpec fresh p os size]),← emitEdits]
  exact (emittedEdits writer dest xs items rows).mpr writes

theorem advanceFromNames {diff head s os rs} {d : Storage} {m : PartMedia}
    (writer : Writer diff head s os)
    (trace : ∀ i j, m.attempt (i,j) = d.attempts i j)
    (run : writeEdits d 0 os (entries s) = some rs)
    (keep : retainedList m d.five 0 os (entries s))
    {files extra} (dir : DirectoryImage m files extra)
    {g : Replication.Group Manifest (fullPlan d.crc s os)} (v : Concrete g)
    (ghost : Nat → ReplicaVote.Slots)
    (fresh : Word) (inc : head.val < fresh.val) (next : Buffer)
    (limit : next.val.length ≤ vecLimit) :
    ∃ p t xs, readNamedPrior files ghost v head diff d = ok (some p) ∧
      typedStage diff p.headers p.blocks p.current next = ok (some xs) ∧
      advance diff s next = ok (some t) ∧ xs.map toEdit = entries t ∧
      originsAt fresh p os 0 xs = origins fresh (entries s) os (entries t) ∧
      Writer diff fresh t (originsAt fresh p os 0 xs) ∧
      ∀ (dest : Storage) (live : Nat → Prop) (paths : PartPaths live) start final,
        PartSteps paths dest fresh p os 0 xs start final →
        ∃ rows, replica.emit_edits source (editSink (guardedStep dest fresh p os)) xs [] =
          ok (.Ok (),rows) ∧ writeEdits dest 0 (originsAt fresh p os 0 xs) (entries t) = some rows := by
  obtain ⟨p,read,headers,blocks,current,prior⟩ :=
    priorFromNames writer trace run keep dir v ghost
  obtain ⟨t,xs,adv,stage,items⟩ := writerSource writer p.headers p.blocks next headers blocks
  have size : (retained p).length = os.length := by
    rw [prior,(writerInvariant writer).2.1]
  have eq : originsAt fresh p os 0 xs = origins fresh (entries s) os (entries t) := by
    rw [originsAtSpec fresh p os size,prior,List.drop_zero,List.drop_zero,items]
  have step := Writer.step writer fresh inc next limit adv
  rw [← eq] at step
  exact ⟨p,t,xs,read,by rw [current]; exact stage,adv,items,eq,step,
    fun _ _ _ _ _ steps => guardedFromSteps size items step steps⟩

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
