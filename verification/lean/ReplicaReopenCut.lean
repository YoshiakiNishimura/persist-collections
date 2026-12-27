import ReplicaSecondBoot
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

def selectedHead (g x : Gen) (r : replica.Outcome) (kept : Bool) :=
  if firstVisible kept r then x else g

theorem reopenCut {n xs g} (hist : CacheHistory n xs g false)
    (x : Gen) (alloc : cachedNext g false = some x.1)
    (policy : ∀ y ∈ xs, y.2.1 = x.2.1)
    (r : replica.Outcome) (kept removed : Bool)
    (state : CacheHistory (cacheCut xs n x kept removed r).1
      (cacheCut xs n x kept removed r).2 (cacheAfter g x r).1 (cacheAfter g x r).2)
    (tails : List String) {es : List RawEntry}
    (order : es.Perm (baseline (cacheCut xs n x kept removed r).2 tails)) :
    let cut := cacheCut xs n x kept removed r
    let head := selectedHead g x r kept
    CacheHistory cut.1 cut.2 head false ∧
    replica.try_newest decimalProducer ⟨es,none,∅⟩ = ok (.Ok (some head)) ∧
    (r = .Uncertain → cachedNext (cacheAfter g x r).1 (cacheAfter g x r).2 = none) ∧
    (firstVisible kept r = false → cachedNext head false = some x.1) := by
  intro cut head
  have live := (cacheInvariant state).1
  have old := (cacheInvariant hist).2 rfl
  have fresh := (nextSpec (cacheInvariant hist).1).2 x.1 (by rw [cachedEq old,alloc])
  have same := policy g (newestMember old)
  have win : replica.newest source cut.2 = ok (some head) := by
    cases r with
    | Rejected => exact old
    | Published => exact (cacheInvariant state).2 rfl
    | Uncertain =>
      cases kept with
      | false => exact old
      | true => exact newestAt live x (by simp [cacheCut]) fresh
  have reopened := CacheHistory.reopen state (.refl _) win
  have uniform : ∀ y ∈ cut.2, y.2.1 = head.2.1 := by
    intro y mem
    have inside : y ∈ x::xs := by
      cases r <;> cases kept <;> cases removed <;> simp [cut,cacheCut] at mem ⊢ <;> grind
    have hy : y.2.1 = x.2.1 := by
      rcases List.mem_cons.mp inside with rfl | m
      · rfl
      · exact policy _ m
    unfold head selectedHead
    split <;> simp_all
  refine ⟨reopened,?_,?_,?_⟩
  · rw [decimalProducerEq,kernelOrder order,← decimalProducerEq]
    exact scanBaseline reopened uniform tails
  · rintro rfl; rfl
  · intro absent
    simpa [head,selectedHead,absent] using alloc

theorem secondReopen {es five rows f header payload}
    (present : BootPresent es (firstGen five .whole))
    (named : raw header.val = ReplicaName.name (firstGen five .whole))
    (vote : EnvelopeRead five rows f header payload) (kind : UnitKind)
    {x pre} (planned : planAfterOpen es rows f kind = ok (some (x,pre)))
    {body a attempt base other start r disk}
    (enc : replica.seal_trailer pairAdapter f pre body = ok a)
    (run : replica.publish (diskPublisher pre body (Array.to_slice a) attempt base other)
      start x.2.1 = ok (r,disk)) (kept removed : Bool)
    (tails : List String) {after : List RawEntry}
    (order : after.Perm (baseline
      (cacheCut [firstGen five .whole] 1 x kept removed r).2 tails)) :
    let g := firstGen five .whole
    let cut := cacheCut [g] 1 x kept removed r
    let head := selectedHead g x r kept
    CacheHistory cut.1 cut.2 head false ∧
    replica.try_newest decimalProducer ⟨after,none,∅⟩ = ok (.Ok (some head)) ∧
    (r = .Uncertain → cachedNext (cacheAfter g x r).1 (cacheAfter g x r).2 = none) ∧
    cachedNext head false = some (if firstVisible kept r then 3#u64 else 2#u64) := by
  obtain ⟨id,_,state,_⟩ := secondDiskStep present named vote kind planned enc run kept removed
  subst x
  have hist := (openWholeBoot present named vote).2
  obtain ⟨reopen,scan,blocked,reuse⟩ := reopenCut hist _ (secondAllocation five kind)
    (by simp [firstGen,secondGen]) r kept removed state tails order
  refine ⟨reopen,scan,blocked,?_⟩
  cases seen : firstVisible kept r
  · exact reuse seen
  · simp [selectedHead,seen,cachedNext,secondGen,U64.checked_add]
    decide +kernel

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
