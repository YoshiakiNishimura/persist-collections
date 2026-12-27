import ReplicaStageGate
import ReplicaStatKernel
import ReplicaMetadata
import ReplicaLatchStep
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

def realNames (xs : List Buffer) :=
  xs.filter fun b => keepName (some (raw b.val))

theorem retainedName (b : Buffer) :
    keepName (some (raw b.val)) = false ↔
      b.val = [46#u8] ∨ b.val = [46#u8,46#u8] := by
  have one : raw b.val = [46] ↔ b.val = [46#u8] := rawInj b.val [46#u8]
  have two : raw b.val = [46,46] ↔ b.val = [46#u8,46#u8] := rawInj b.val [46#u8,46#u8]
  simp only [keepName,ne_eq,Option.some.injEq,one,two,decide_eq_false_iff_not]
  grind

theorem navigationMatch (b : Buffer) :
    replica.navigation_entry b = ok (!keepName (some (raw b.val))) := by
  simp only [navigationKernel,← retainedName]
  cases keepName (some (raw b.val)) <;> rfl

def facts (x : StageSample) : StageCheck :=
  ⟨x.dev.val,x.parent.val,x.user.val,x.effective.val,x.mode.val,x.laterUser.val,
    x.laterMode.val,decide (realNames x.entries = []),some (x.namedDev.val,x.namedIno.val)⟩

def objectId (x : StageSample) : Identity := (x.dev.val,x.ino.val)

theorem gateEquivalent (x : StageSample) :
    x.check = ok true ↔ (facts x).accept (objectId x) = true := by
  rw [stageSampleIff,acceptIff]
  simp [facts,objectId,realNames,List.filter_eq_nil_iff,retainedName]
  grind

theorem protectedByKernel {s : WholeState} (head : s.Valid)
    (o : Observation s.disk s.base s.current.2.1)
    {v : View} {id : Identity} (x : StageSample)
    (faithful : realNames x.entries = [] → vacant v (objectId x))
    (rows : v.slots id = o.rows) (data : List ReplicaSize.Row)
    (passed : x.check = ok true) :
    (stageWrite v (objectId x) data).slots id = o.rows := by
  apply protectedRows head o (facts x) (stage := objectId x) _ rows data
  · simp [guardedStage,(gateEquivalent x).mp passed]
  · simpa [facts] using faithful

theorem extractedStageRecovery {s : WholeState} {w phase side last attrs decode}
    (head : s.Valid)
    (safe : SafeOpen s.entries s.disk s.base s.current.2.1 s.digest w phase side last attrs decode)
    {tails listing probes} (walk : DirectoryWalk (dirents s.entries tails) listing [])
    (metadata : List.Forall₂ MatchesDirent probes listing)
    (o : Observation s.disk s.base s.current.2.1)
    {before after : View} (x : StageSample) (passed : x.check = ok true)
    (faithful : realNames x.entries = [] → vacant after (objectId x)) (data : List ReplicaSize.Row) {root guard id : Identity} (valid : verified before root guard)
    (lookup : after.generationDir root (ReplicaName.name s.current) = some id)
    (rows : after.slots id = o.rows) :
    let es := (probes.filter keepProbe).map normalizeProbe
    let v := MigrationCTL.version w side
    checked before (stageWrite after (objectId x) data) root guard es s.digest decode v.number = ok (some (attrs side,v)) ∧
    v.value.Valid ∧ Above v last ∧ AG engine (w,phase,recovered side) (guarantee engine last) := by
  apply recovery head safe walk metadata o valid (id := id)
  · exact lookup
  · exact protectedByKernel head o x faithful rows data passed

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
