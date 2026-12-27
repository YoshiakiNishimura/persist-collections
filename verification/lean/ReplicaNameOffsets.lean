import ReplicaDecimalGate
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

def readBuffer (b : Buffer) : Result (Option Gen) := do
  let opt ← core.slice.index.SliceIndexRangeUsizeSlice.get ⟨4#usize,24#usize⟩ b
  match opt with
  | none => ok none
  | some ds => do
      let w ← replica.generation_number source ds.val ds.len
      ok (gate (raw b.val) w)

theorem readBufferEq (b : Buffer) : readBuffer b = ok (parseName (raw b.val)) := by
  rw [← readEq]
  have h : ((raw b.val).drop 4 |>.take 20).map unpack = (b.val.drop 4).take 20 := by
    rw [List.map_take,List.map_drop,unpackRaw]
  unfold readBuffer readName
  rw [h]
  by_cases short : b.val.length < 24
  · simp [raw,core.slice.index.SliceIndexRangeUsizeSlice.get,short,not_le.mpr short]
  have twenty : 20 ≤ b.val.length - 4 := by omega
  simp [raw,short,core.slice.index.SliceIndexRangeUsizeSlice.get,le_of_not_gt short,List.slice]
  congr 2
  apply UScalar.eq_of_val_eq
  simp [min_eq_left twenty]

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
