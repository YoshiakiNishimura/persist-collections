import ReplicaRepairPublish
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

theorem freshGate (g : Word) (sameUnit : Bool) :
    replica.use_prior true g sameUnit = ok false := by
  simp [replica.use_prior]

theorem ordinaryGate (g : Word) (sameUnit : Bool) :
    replica.use_prior false g sameUnit =
      ok (if g > 0#u64 then sameUnit else false) := by
  simp [replica.use_prior]
  split <;> simp_all

def loadPrior {α : Type} (fresh : Bool) (g : Word) (sameUnit : Bool)
    (load : Unit → Result α) : Result (Option α) := do
  let allowed ← replica.use_prior fresh g sameUnit
  if allowed then do
    let item ← load ()
    ok (some item)
  else ok none

theorem skipRepairHistory {α : Type} (g : Word) (sameUnit : Bool) (load : Unit → Result α) :
    loadPrior true g sameUnit load = ok none := by
  simp [loadPrior,freshGate]

-- Model the no-prior Log/Differential branch of units::stage.
def repairEmission {α : Type} (g head : Word) (load : Unit → Result α)
    (b : Buffer) (d : Storage) := do
  let prior ← loadPrior true g true load
  match prior with
  | none => replica.emit_edits source (editSink (recordEdit d [head])) [typedLiteral b] []
  | some _ => .fail .panic

theorem freshLiteral {α : Type} (g head : Word) (positive : 0 < head.val)
    (load : Unit → Result α) (b : Buffer) (limit : b.val.length ≤ vecLimit)
    (d : Storage) (rs : List Part) (mode : Bool) :
    repairEmission g head load b d = ok (.Ok (),rs) ↔
      writeEdits d 0 [head] (entries (single b)) = some rs := by
  simp [repairEmission,skipRepairHistory]
  exact literalEmission mode head positive b limit d rs

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
