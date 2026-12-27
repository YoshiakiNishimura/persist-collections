import ReplicaRestartChoice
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

def firstGen (five : Bool) (kind : UnitKind) : Gen := (1#u64,five,kind)

theorem firstAllocation (five : Bool) (kind : UnitKind) :
    cachedNext (0#u64,five,kind) false = some (firstGen five kind).1 := by
  simp [cachedNext,firstGen,U64.checked_add]
  decide +kernel

theorem firstCache (five : Bool) (kind : UnitKind) :
    CacheHistory 1 [firstGen five kind] (firstGen five kind) false := by
  have live := Live.initial (firstGen five kind) (by rfl)
  exact .opened live (newestAt live _ (by simp) rfl)

theorem emptyListing (tails : List String) :
    replica.try_newest decimalProducer ⟨baseline [] tails,none,∅⟩ = ok (.Ok none) := by
  have order : (baseline [] tails).Perm (tails.map stagedDir ++ baseline [] []) := by
    simpa [baseline] using (List.perm_middle (l₁ := tails.map stagedDir) (l₂ := ([] : List RawEntry))
      (a := stringEntry "replicas.lock" false)).symm
  rw [orphanScan tails _ _ order,decimalProducerEq,kernelEq]
  change readDirectory (baseline [] []) = _
  rw [directoryResult,eventsStream]
  have cls := renderedClassify (.lock false)
  simp [baseline,stream,cls,rustEvent]

def firstListing (five : Bool) (kind : UnitKind) (kept : Bool) (tails : List String) :=
  baseline (if kept then [firstGen five kind] else []) tails

theorem firstScan (five : Bool) (kind : UnitKind) (kept : Bool) (tails : List String)
    {es : List RawEntry} (order : es.Perm (firstListing five kind kept tails)) :
    replica.try_newest decimalProducer ⟨es,none,∅⟩ =
      ok (.Ok (if kept then some (firstGen five kind) else none)) := by
  rw [decimalProducerEq,kernelOrder order,← decimalProducerEq]
  cases kept with
  | false => exact emptyListing tails
  | true => exact scanBaseline (firstCache five kind) (by simp) tails

def createPermitted (es : List RawEntry) : Result Bool := do
  let result ← replica.try_newest decimalProducer ⟨es,none,∅⟩
  match result with
  | .Ok none => ok true
  | _ => ok false

theorem firstRetry (five : Bool) (kind : UnitKind) (kept : Bool) (tails : List String)
    {es : List RawEntry} (order : es.Perm (firstListing five kind kept tails)) :
    createPermitted es = ok (!kept) := by
  unfold createPermitted
  rw [firstScan five kind kept tails order]
  cases kept <;> simp

theorem invalidNoRetry {e : RawEntry} (bad : classifyRaw e = none)
    (rest : List RawEntry) {es : List RawEntry} (order : es.Perm (e::rest)) :
    createPermitted es = ok false := by
  unfold createPermitted
  rw [invalidStopsScan bad rest order]
  simp

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
