import ReplicaFreshVote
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

namespace FreshJob
variable (q : FreshJob diff)

def publish (w : World diff) :=
  replica.publish (fileCallbacks q.gen q.other q.good) ((roundGen diff w.round,false),none)
    w.round.store.five

theorem physicalRestart (w : World diff)
    (alloc : cachedNext (roundGen diff w.round) false = some q.head)
    (same : q.store.five = w.round.store.five)
    (input : readsImage w q.bytes)
    {live} (b : Blocks live q.store.five) (initial : Medium)
    (unlinked : ∀ j, j < (width q.store.five).val → (q.store.attempts 0 j).linked = false)
    (bad : List Nat) (minority : 2 * bad.length < (width q.store.five).val)
    (damage : PartKey → ReplicaSize.Row) (fault : Nat → ReplicaSize.Row)
    (kept removed : Bool) {result state tag}
    (cb : q.publish w = ok (result,state,tag)) :
    ∃ u : World diff,
      u.generations = (cacheCut w.generations w.round.head.val q.gen kept removed result).2 ∧
      u.round.head.val = (if firstVisible kept result then q.head.val else w.round.head.val) ∧
      w.last ≤ acknowledged w.last q.gen result ∧ acknowledged w.last q.gen result ≤ u.last ∧
      readsImage u w.round.bytes ∧ MonotoneRead w u ∧
      AG (machine diff) (point u) (guarantee (machine diff) (version w)) := by
  unfold publish at cb
  apply freshRestart w q.gen alloc same cb kept removed
  intro shown
  have cache := (crashInvariant w.history).2.1
  have succ := (nextSpec (cacheInvariant cache).1).2 q.head
    (by rw [cachedEq ((cacheInvariant cache).2 rfl),alloc])
  have positive : 0 < q.head.val := by omega
  have gate : q.gated .Stage = true := visibleStage q.gated cb shown
  have accepted : result ≠ .Rejected := by intro eq; simp [eq,firstVisible] at shown
  have run := (barrierCacheRun (callbackSpec cb).1).1
  rw [← same] at run
  obtain ⟨final,steps,_⟩ := emittedParts q.store b initial q.head q.p []
    [typedLiteral q.bytes] (codecGate q.encoded q.device) gate
  have reads : InitialReads (d := q.store) b initial q.head q.p [] 0 [typedLiteral q.bytes] := by
    refine ⟨?_,trivial⟩
    intro hn hx j hj linked
    rw [unlinked j hj] at linked
    contradiction
  let fs : Inodes := ⟨bad,initial,initial,fun _ _ => rfl⟩
  have bound (row : List Nat) (distinct : row.Nodup) :
      2 * (row.map (fun j => bad.contains j)).count true < (width q.store.five).val :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (inodeBound fs row distinct)) minority
  have row := bound _ (distinctRows steps (fun _ _ => rfl) reads 0 le_rfl (by simp))
  let ids := fun j => b.floor + 5 + j
  have unique : ((List.range (width q.store.five).val).map ids).Nodup :=
    List.Nodup.map_on (fun i _ j _ => Nat.add_left_cancel) List.nodup_range
  obtain ⟨r,gen,ready,bytes,_⟩ := q.placedVote positive gate run accepted (b := b) steps
    unlinked bad damage fault row (by
      simpa only [List.map_map,Function.comp_def,ids] using bound _ unique)
  exact ⟨r,gen,ready,bytes.trans (readUnique input)⟩

theorem publishTotal (w : World diff) :
    ∃ result state tag, q.publish w = ok (result,state,tag) :=
  callbackTotal _ _ _ _ _

theorem hiddenRestart (w : World diff)
    (alloc : cachedNext (roundGen diff w.round) false = some q.head)
    (same : q.store.five = w.round.store.five)
    (kept removed : Bool) {result state tag}
    (cb : q.publish w = ok (result,state,tag))
    (hidden : firstVisible kept result = false) :
    ∃ u : World diff, u.round.head.val = w.round.head.val ∧
      readsImage u w.round.bytes ∧
      AG (machine diff) (point u) (guarantee (machine diff) (version w)) := by
  obtain ⟨u,_,head,_,_,reading,_,ctl⟩ := freshRestart w q.gen alloc same cb kept removed
    (by simp [hidden])
  exact ⟨u,by simpa [hidden] using head,reading,ctl⟩

end FreshJob
end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
