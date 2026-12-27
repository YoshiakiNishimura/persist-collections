import ReplicaStageAt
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

-- An empty stage has no readable manifest size. Rows can still contain
-- probes for missing files. The live head has a successful size vote.
def vacant (v : View) (stage : Identity) :=
  ∀ row ∈ v.slots stage, row.1 = none

theorem distinctStage {s : WholeState} (head : s.Valid)
    (o : Observation s.disk s.base s.current.2.1)
    {v : View} {stage id : Identity} (empty : vacant v stage)
    (rows : v.slots id = o.rows) : id ≠ stage := by
  intro same
  subst id
  obtain ⟨len,sizes,_,_,sizing,_,_,vote,_⟩ := WholeHead.votes head o
  have count := ((ReplicaSize.sizeIff _ _ _).mp vote).2
  have hit := List.count_pos_iff.mp (Nat.zero_lt_of_lt count)
  rw [sizing,← rows] at hit
  obtain ⟨row,mem,eq⟩ := List.mem_map.mp hit
  rw [empty row mem] at eq
  cases eq

def stageWrite (v : View) (stage : Identity) (data : List ReplicaSize.Row) : View :=
  { v with slots := Function.update v.slots stage data }

theorem stageWriteRecovery {s : WholeState} {w phase side last attrs decode}
    (head : s.Valid)
    (safe : SafeOpen s.entries s.disk s.base s.current.2.1 s.digest w phase side last attrs decode)
    {tails listing probes} (walk : DirectoryWalk (dirents s.entries tails) listing [])
    (metadata : List.Forall₂ MatchesDirent probes listing)
    (o : Observation s.disk s.base s.current.2.1)
    {before after : View} {stage : Identity} (empty : vacant after stage) (data : List ReplicaSize.Row) {root guard id : Identity} (valid : verified before root guard)
    (lookup : after.generationDir root (ReplicaName.name s.current) = some id)
    (rows : after.slots id = o.rows) :
    let es := (probes.filter keepProbe).map normalizeProbe
    let v := MigrationCTL.version w side
    checked before (stageWrite after stage data) root guard es s.digest decode v.number = ok (some (attrs side,v)) ∧
    v.value.Valid ∧ Above v last ∧ AG engine (w,phase,recovered side) (guarantee engine last) := by
  apply recovery head safe walk metadata o valid (id := id)
  · exact lookup
  · simpa [stageWrite,Function.update,distinctStage head o empty rows] using rows

structure StageCheck where
  device : Nat
  parentDevice : Nat
  uid : Nat
  effectiveUid : Nat
  mode : Nat
  laterUid : Nat
  laterMode : Nat
  empty : Bool
  binding : Option Identity

def StageCheck.accept (c : StageCheck) (stage : Identity) : Bool :=
  c.device == c.parentDevice && c.uid == c.effectiveUid && c.mode % 512 == 448 &&
  c.empty && c.uid == c.laterUid && c.mode == c.laterMode && c.binding == some stage

theorem acceptIff (c : StageCheck) (stage : Identity) :
    c.accept stage = true ↔
      c.device = c.parentDevice ∧ c.uid = c.effectiveUid ∧ c.mode % 512 = 448 ∧
      c.empty = true ∧ c.uid = c.laterUid ∧ c.mode = c.laterMode ∧ c.binding = some stage := by
  simp [StageCheck.accept,and_assoc]

def guardedStage (c : StageCheck) (v : View) (stage : Identity)
    (data : List ReplicaSize.Row) :=
  if c.accept stage then some (stageWrite v stage data) else none

theorem refusedStage (c : StageCheck) (v : View) (stage : Identity)
    (data : List ReplicaSize.Row) (bad : c.accept stage = false) :
    guardedStage c v stage data = none := by simp [guardedStage,bad]

theorem protectedRows {s : WholeState} (head : s.Valid)
    (o : Observation s.disk s.base s.current.2.1)
    {v next : View} {stage id : Identity} (c : StageCheck)
    (faithful : c.empty = true → vacant v stage)
    (rows : v.slots id = o.rows) (data : List ReplicaSize.Row)
    (go : guardedStage c v stage data = some next) :
    next.slots id = o.rows := by
  unfold guardedStage at go
  split at go
  next yes =>
    have empty := faithful ((acceptIff c stage).mp yes).2.2.2.1
    cases go
    simpa [stageWrite,Function.update,distinctStage head o empty rows] using rows
  next => contradiction

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
