import ReplicaExactLatch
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

theorem rawCTL {s : Backed diff} (q : Input s) (reply : replica.Reply)
    {head} (alloc : cachedNext (roundGen diff s.world.round) false = some head) :
    let g := roundGen diff s.world.round
    let x : Gen := (head,q.d.five,if diff then .diff else .log)
    let run := latchedRun q.toRequest head reply
    (∃ result latch, run = ok (result,latch)) ∧
    ∀ result latch, run = ok (result,latch) →
      latch = returned g x (q.device .Retire) reply result ∧
      finishLatch latch = cacheAfter g x result ∧
      ((finishLatch latch).2 = true ↔ result = .Uncertain) ∧
      (∀ read : Unit → Result (Option Payload),
        onHandle (finishLatch latch) read = none ↔ result = .Uncertain) ∧
      (result = .Uncertain → cachedNext (finishLatch latch).1 (finishLatch latch).2 = none) ∧
      (result = .Published → q.device .Retire = false →
        latch.state = .Failed ∧ finishLatch latch = (x,false)) ∧
      ∃ t, ExtendsDisk s t ∧ SafeFrom s.world t.world ∧
        ∀ slots, readNamedFull t.world.round.files slots t.world.round.vote t.world.round.head
          diff t.world.round.store = ok (some (raw (if firstVisible q.kept result then
            q.bytes else s.world.round.bytes).val)) := by
  intro g x run
  obtain ⟨result,state,t,projected,failed,guardedRead,blocked,step,path,full⟩ :=
    latchRead q reply alloc
  unfold latchedRun at projected
  dsimp only at projected
  obtain ⟨actual,cache⟩ := rawFromProjection projected
  change run = ok (result,returned g x (q.device .Retire) reply result) at actual
  refine ⟨⟨_,_,actual⟩,?_⟩
  intro out latch observed
  rw [actual,Result.ok.injEq] at observed
  cases observed
  have eq : finishLatch (returned g x (q.device .Retire) reply result) = state := by
    rw [cache]
    cases result <;> cases reply <;> cases q.device .Retire <;>
      simp [returned,finishLatch,cacheAfter,g,x]
  refine ⟨rfl,eq.trans cache,by rw [eq]; exact failed,by rw [eq]; exact guardedRead,
    by rw [eq]; exact blocked,?_,t,step,path,full⟩
  intro published cleanup
  simp [published,cleanup,returned,finishLatch]

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
