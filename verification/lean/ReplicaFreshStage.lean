import ReplicaPriorGate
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

namespace Reopened
variable {diff : Bool}

theorem noOldOrigin (head : Word) (p : PriorImage) (n : Nat) (x : DiskEdit) :
    guardedOrigin p [] head n x = head := by
  simp [guardedOrigin]

theorem literalStep (d : Storage) (head : Word) (p : PriorImage) (b : Buffer) :
    sequenceEdits (guardedStep d head p []) [] [typedLiteral b] =
    sequenceEdits (recordEdit d [head]) [] [typedLiteral b] := by
  simp [sequenceEdits,guardedStep,recordEdit,noOldOrigin]
  cases writeRecord d 0 head (toEdit (typedLiteral b)).body <;> rfl

theorem literalRows {α : Type} (g head : Word) (load : Unit → Result α)
    (b : Buffer) (d : Storage) (p : PriorImage) :
    repairEmission g head load b d =
      ok (sequenceEdits (guardedStep d head p []) [] [typedLiteral b]) := by
  simp [repairEmission,skipRepairHistory,emitEdits,literalStep]

def literalGate (d : Storage) (head : Word) (p : PriorImage) (b : Buffer)
    (encode : Manifest → Option Buffer) (device : replica.Barrier → Bool) :=
  emitGate d head p [] [typedLiteral b]
    (codecGate (encodedRows encode d b head p [] [typedLiteral b]) device) .Stage

theorem literalGateIff {α : Type} (g head : Word) (load : Unit → Result α)
    (b : Buffer) (d : Storage) (p : PriorImage)
    (encode : Manifest → Option Buffer) (device : replica.Barrier → Bool) :
    literalGate d head p b encode device = true ↔
      device .Stage = true ∧ ∃ rows buf,
        repairEmission g head load b d = ok (.Ok (),rows) ∧
        encode (writtenPlan d b [head] [typedLiteral b]) = some buf := by
  unfold literalGate
  rw [literalRows g head load b d p]
  cases h : sequenceEdits (guardedStep d head p []) [] [typedLiteral b] with
  | mk status rows =>
    cases status with
    | Err e => simp [emitGate,codecGate,encodedRows,h,Result.ok.injEq]
    | Ok u =>
      have run : replica.emit_edits source (editSink (guardedStep d head p []))
          [typedLiteral b] [] = ok (.Ok (),rows) := by rw [emitEdits,h]
      have plan := (emittedPlanEq b run).2
      simp only [originsAt,noOldOrigin] at plan
      simp [emitGate,codecGate,encodedRows,h,plan,Result.ok.injEq,Option.isSome_iff_exists]

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
