import ReplicaRetirement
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

theorem scanCached {n xs g} (hist : CacheHistory n xs g false)
    (uniform : ∀ y ∈ xs, y.2.1 = g.2.1)
    (extras : List String) {es : List RawEntry}
    (order : es.Perm (extras.map stagedDir ++ baseline xs [])) :
    replica.try_newest decimalProducer ⟨es,none,∅⟩ = ok (.Ok (some g)) := by
  obtain ⟨live,scan⟩ := cacheInvariant hist
  have winner := scan rfl
  rw [ReplicaStorage.newest,Result.ok.injEq] at winner
  obtain ⟨items,image,covers,_⟩ := baselineFacts live [] (by simp)
  have good : valid Prod.fst none [] xs :=
    (validIff _ _ _ _).mpr ⟨(ReplicaNamespace.invariant live).1,by simp,g.2.1,.inl rfl,uniform⟩
  rw [orphanScan extras _ _ order,decimalProducerEq,kernelEq]
  change readDirectory (baseline xs []) = _
  rw [directoryResult,eventsStream,streamFold,renderedScan image,Option.bind_some,covers,
      ite_eq_left good,winner]
  rfl

def retainedGenerations (xs : List Gen) (x : Gen) (n : Nat) (removed : Bool) :=
  if removed then (x::xs).filter fun y => decide (y.1.val ≠ n) else x::xs

theorem retirementScan {n xs g} (hist : CacheHistory n xs g false)
    (x : Gen) (alloc : cachedNext g false = some x.1)
    {other good five state tag}
    (run : replica.publish (fileCallbacks x other good) ((g,false),none) five =
      ok (.Published,state,tag))
    {old active s t} (ret : Retirement old active s t) (removed : Bool)
    (policy : ∀ y ∈ xs, y.2.1 = x.2.1)
    (extras : List String) {es : List RawEntry}
    (order : es.Perm (extras.map stagedDir ++ baseline (retainedGenerations xs x n removed) [])) :
    state = (x,false) ∧ t.view active = s.view active ∧
      replica.try_newest decimalProducer ⟨es,none,∅⟩ = ok (.Ok (some x)) := by
  obtain ⟨eq,_,frame⟩ := retireWinner hist x alloc run ret removed
  have h := barrierHistory hist x alloc (callbackSpec run).1 true removed
  rw [eq] at h
  have uniform : ∀ y ∈ retainedGenerations xs x n removed, y.2.1 = x.2.1 := by
    intro y hy
    have mem : y ∈ x::xs := by
      unfold retainedGenerations at hy
      split at hy
      · exact (List.mem_filter.mp hy).1
      · exact hy
    rcases List.mem_cons.mp mem with rfl|oldY
    · rfl
    · exact policy y oldY
  exact ⟨eq,frame,scanCached h uniform extras order⟩

theorem invalidStopsScan {e : RawEntry} (bad : classifyRaw e = none)
    (rest : List RawEntry) {es : List RawEntry} (order : es.Perm (e::rest)) :
    replica.try_newest decimalProducer ⟨es,none,∅⟩ = ok (.Err 0) := by
  rw [decimalProducerEq,kernelOrder order,kernelEq]
  change readDirectory (e::rest) = _
  rw [directoryResult,eventsStream]
  simp [stream,bad,rustEvent]

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
