import ReplicaManifestFrame
import ReplicaSharedMask
import ReplicaFloor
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

theorem builtSeparate {r base} (built : BuiltAt r base) :
    ∃ first, separated base r first := by
  cases built with
  | build b steps eq names => exact ⟨_,steppedSeparation steps eq names _⟩

theorem publishedSource {diff xs r last next}
    (past : CrashRounds diff xs r last)
    (done : CompletedRound diff r next)
    (alloc : cachedNext (roundGen diff r) false = some next.head)
    (same : next.store.five = r.store.five)
    (f : PairDigest) (pre body : Buffer) (attempt : Nat → ReplicaSeal.Attempt)
    (other : replica.Barrier → Bool) (result : replica.Outcome)
    (inner : Payload → Option Manifest)
    (named : raw pre.val = ReplicaName.name (roundGen diff next))
    (checked : inner (raw body.val) = some next.plan)
    {a} (enc : replica.seal_trailer pairAdapter f pre body = ok a)
    (fits : (wire f (raw pre.val) (raw body.val)).length ≤ Usize.max)
    (run : replica.publish (barriers other (fun i => completed (attempt i) pre body
      (Array.to_slice a))) () next.store.five = ok (result,()))
    (kept removed : Bool) (visible : firstVisible kept result = true) :
    let x := roundGen diff next
    let cut := cacheCut xs r.head.val x kept removed result
    let out := fun i => output (attempt i) pre body (Array.to_slice a)
    ∃ base first, BuiltAt next base ∧ separated base next first ∧
      let disk := replaceDisk base (putSlots base.bytes first out (width next.store.five).val)
      Refreshable diff cut.2 next (acknowledged last x result) disk ∧
      ∃ src : ManifestSource diff next disk, src.first = first ∧
        src.result = result ∧ src.digest = f ∧ src.pre = pre ∧ src.body = body ∧ src.inner = inner := by
  intro x cut out
  have accepted : result ≠ .Rejected := by intro eq; simp [eq,firstVisible] at visible
  let good := fun i => completed (attempt i) pre body (Array.to_slice a)
  have cached : replica.publish (cacheBarriers x other good)
      (roundGen diff r,false) r.store.five = ok (result,cacheAfter (roundGen diff r) x result) := by
    rw [barrierCacheEq,← same]
    unfold good
    rw [run]
    simp only [bind_ok]
    rfl
  obtain ⟨base,built,back,renew⟩ := physicalBacking done
  obtain ⟨first,apart⟩ := builtSeparate built
  obtain ⟨writes,stored⟩ := acceptedStore enc run accepted fits base.bytes first
  have ready : Refreshable diff cut.2 next (acknowledged last x result) base := by
    refine ⟨back,?_⟩
    intro bad damage budget
    apply CrashRounds.reboot (removed := removed) past alloc same cached
    rw [visible]
    exact .shown rfl (renew bad damage budget)
  refine ⟨base,first,built,apart,manifestRefresh ready apart writes,⟨first,f,pre,body,attempt,other,result,inner,named,checked,accepted,?_⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩
  intro trailer encoded
  rw [enc,Result.ok.injEq] at encoded
  subst trailer
  exact ⟨run,fun j hj => (stored j hj).1⟩

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
