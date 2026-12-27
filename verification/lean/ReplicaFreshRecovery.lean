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

theorem visibleImage (w : World diff)
    (alloc : cachedNext (roundGen diff w.round) false = some q.head)
    (same : q.store.five = w.round.store.five)
    {live} (b : Blocks live q.store.five) (initial : Medium)
    (unlinked : ∀ j, j < (width q.store.five).val → (q.store.attempts 0 j).linked = false)
    (bad : List Nat) (minority : 2 * bad.length < (width q.store.five).val)
    (damage : PartKey → ReplicaSize.Row) (fault : Nat → ReplicaSize.Row)
    (kept : Bool) {result state tag}
    (cb : q.publish w = ok (result,state,tag)) (shown : firstVisible kept result = true) :
    ∃ r, roundGen diff r = q.gen ∧ Ready diff r ∧ r.bytes = q.bytes ∧
      ∃ img : DiskImage diff r, img.src.first = b.floor + 5 ∧
        (∀ k, k < b.floor → img.base.bytes k = initial k) ∧
        IndependentRows r img.base ∧
        ∀ mask corrupt, withinBudget img.base r mask →
          Ready diff (observeRound img.base r mask corrupt) := by
  unfold publish at cb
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
  obtain ⟨r,gen,ready,bytes,_,_,_,_,_,_,_,_,img,_,pos,frame,rows,renew⟩ := q.placedImage positive gate run accepted (b := b) steps
    unlinked bad damage fault row (by
      simpa only [List.map_map,Function.comp_def,ids] using bound _ unique)
  exact ⟨r,gen,ready,bytes,img,pos,frame,rows,renew⟩

theorem visibleBackingDisk (w : World diff)
    (alloc : cachedNext (roundGen diff w.round) false = some q.head)
    (same : q.store.five = w.round.store.five)
    {live} (b : Blocks live q.store.five) (initial : Medium)
    (unlinked : ∀ j, j < (width q.store.five).val → (q.store.attempts 0 j).linked = false)
    (bad : List Nat) (minority : 2 * bad.length < (width q.store.five).val)
    (damage : PartKey → ReplicaSize.Row) (fault : Nat → ReplicaSize.Row)
    (kept removed : Bool) {result state tag}
    (cb : q.publish w = ok (result,state,tag)) (shown : firstVisible kept result = true) :
    ∃ t : Backed diff,
      t.world.generations = (cacheCut w.generations w.round.head.val q.gen kept removed result).2 ∧
      roundGen diff t.world.round = q.gen ∧ t.world.round.bytes = q.bytes ∧
      t.world.last = q.head.val ∧ robust t ∧ t.image.src.first = b.floor + 5 ∧
      ∀ k, k < b.floor → t.image.base.bytes k = initial k := by
  obtain ⟨r,link,ready,bytes,img,pos,frame,rows,renew⟩ :=
    q.visibleImage w alloc same b initial unlinked bad minority damage fault kept cb shown
  let x := q.gen
  have policy : x.2.1 = w.round.store.five := same
  have vis := shown
  have run := (callbackSpec cb).1
  obtain ⟨_,cache,uniform,_⟩ := crashInvariant w.history
  have fresh := (nextSpec (cacheInvariant cache).1).2 x.1
    (by rw [cachedEq ((cacheInvariant cache).2 rfl),alloc]; rfl)
  change roundGen diff r = x at link
  have number : r.head.val = x.1.val := congrArg (fun g : Gen => g.1.val) link
  have widthEq : r.store.five = x.2.1 := congrArg (fun g : Gen => g.2.1) link
  have stateHist := barrierHistory cache x alloc run kept removed
  rw [(barrierCacheRun run).2] at stateHist
  have same : ∀ y ∈ w.generations, y.2.1 = x.2.1 := fun y hy => (uniform y hy).trans policy.symm
  have opened := (reopenCut cache x alloc same result kept removed stateHist [] (.refl _)).1
  have count : (cacheCut w.generations w.round.head.val x kept removed result).1 = r.head.val := by
    rw [number,fresh]
    cases result <;> cases kept <;> simp [firstVisible,cacheCut] at vis ⊢
  rw [count,selectedHead,vis] at opened
  have all : ∀ y ∈ (cacheCut w.generations w.round.head.val x kept removed result).2,
      y.2.1 = r.store.five := by
    intro y hy
    rw [widthEq]
    have sub : y ∈ x::w.generations := by
      cases result <;> cases kept <;> cases removed <;> simp [cacheCut] at hy ⊢ <;> grind
    rcases List.mem_cons.mp sub with rfl|m
    · rfl
    · exact same y m
  have selected : CacheHistory r.head.val
      (cacheCut w.generations w.round.head.val x kept removed result).2 (roundGen diff r) false :=
    by rw [link]; exact opened
  let u : World diff := ⟨_,_,_,CrashRounds.initial ready selected all⟩
  let t : Backed diff := ⟨u,img⟩
  refine ⟨t,rfl,link,bytes,congrArg (fun g : Gen => g.1.val) link,
    ⟨⟨img.backed,?_⟩,rows⟩,pos,frame⟩
  intro mask corrupt small
  exact CrashRounds.initial (renew mask corrupt small) selected all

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
  obtain ⟨r,gen,ready,bytes,_⟩ := q.visibleImage w alloc same b initial unlinked bad minority
    damage fault kept cb shown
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
