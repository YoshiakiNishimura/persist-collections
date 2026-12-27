import ReplicaStageLookup
import ReplicaRetireRecovery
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
abbrev StatId := Std.U64 × Std.U64
def key (x : StatId) : DirKey := (x.1.val,x.2.val)

theorem statEq (a b : StatId) :
    replica.same_object a b = ok (decide (key a = key b)) :=
  identityKernel a.1 a.2 b.1 b.2

def rootChecks (held named locked entry : StatId) : Result Bool := do
  let first ← replica.same_object held named
  if first then replica.same_object locked entry else ok false

theorem rootIff {v : View} {held named locked entry : StatId}
    (path : v.path = some (key named))
    (lock : v.lockEntry (key held) = some (key entry)) :
    rootChecks held named locked entry = ok true ↔ verified v (key held) (key locked) := by
  simp [rootChecks,statEq,verified,path,lock]
  split <;> grind

def retireChecks (old active : StatId) (named : Option StatId) : Result Bool := do
  let same ← replica.same_object old active
  if same then ok false else
    match named with
    | none => ok false
    | some entry => replica.same_object old entry

theorem retireIff (old active : StatId) (named : Option StatId) :
    retireChecks old active named = ok true ↔
    retireGuard (some (key old)) (key active) (named.map key) = some (key old) := by
  cases named <;> simp [retireChecks,statEq,retireGuard]
  split_ifs <;> grind

theorem checkedSweep {old active : StatId} {named : Option StatId} {s t : StageFS}
    (binding : s.named = named.map key) (allowed : retireChecks old active named = ok true)
    (steps : PinnedSweep (key old) s t) :
    Retirement (some (key old)) (key active) s t ∧ t.view (key active) = s.view (key active) := by
  have guard := (retireIff old active named).mp allowed
  rw [← binding] at guard
  have ret := Retirement.sweep guard steps
  exact ⟨ret,retireFrame ret⟩

theorem verifiedRecovery {s : WholeState} {w phase side last attrs decode}
    (head : s.Valid)
    (safe : SafeOpen s.entries s.disk s.base s.current.2.1 s.digest w phase side last attrs decode)
    {tails listing probes} (walk : DirectoryWalk (dirents s.entries tails) listing [])
    (metadata : List.Forall₂ MatchesDirent probes listing)
    (o : Observation s.disk s.base s.current.2.1)
    {before baseView : View} {files : Identity → Contents} (current : Identity → Contents) (x : StageSample) (passed : x.check = ok true)
    (scan : DirectoryWalk (listed (files (objectId x))) (sampled x) [])
    (noInsert : current (objectId x) ⊆ files (objectId x)) (data : List ReplicaSize.Row) {held named locked entry : StatId} {id : Identity}
    (path : before.path = some (key named))
    (lock : before.lockEntry (key held) = some (key entry))
    (checks : rootChecks held named locked entry = ok true)
    (lookup : baseView.generationDir (key held) (ReplicaName.name s.current) = some id)
    (rows : (materialize baseView current s.current.2.1).slots id = o.rows) :
    let es := (probes.filter keepProbe).map normalizeProbe
    let v := MigrationCTL.version w side
    checked before (stageWrite (materialize baseView current s.current.2.1) (objectId x) data) (key held) (key locked) es s.digest decode v.number = ok (some (attrs side,v)) ∧
    v.value.Valid ∧ Above v last ∧ AG engine (w,phase,recovered side) (guarantee engine last) := by
  exact lookupRecovery head safe walk metadata o current x passed scan noInsert data
    ((rootIff path lock).mp checks) lookup rows

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
