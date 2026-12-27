import ReplicaFreshReady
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

-- A reopened image is the new session baseline. The caller's acknowledgement
-- floor is kept separately, including when an uncertain rename survives.
theorem freshRestart (w : World diff) (x : Gen)
    {other good result state tag}
    (alloc : cachedNext (roundGen diff w.round) false = some x.1)
    (policy : x.2.1 = w.round.store.five)
    (cb : replica.publish (fileCallbacks x other good)
      ((roundGen diff w.round,false),none) w.round.store.five = ok (result,state,tag))
    (kept removed : Bool)
    (visible : firstVisible kept result = true →
      ∃ r, roundGen diff r = x ∧ Ready diff r ∧ r.bytes = w.round.bytes) :
    ∃ u : World diff,
      u.generations = (cacheCut w.generations w.round.head.val x kept removed result).2 ∧
      u.round.head.val = (if firstVisible kept result then x.1.val else w.round.head.val) ∧
      w.last ≤ acknowledged w.last x result ∧ acknowledged w.last x result ≤ u.last ∧
      readsImage u w.round.bytes ∧ MonotoneRead w u ∧
      AG (machine diff) (point u) (guarantee (machine diff) (version w)) := by
  have run := (callbackSpec cb).1
  obtain ⟨_,cache,uniform,lower⟩ := crashInvariant w.history
  have fresh := (nextSpec (cacheInvariant cache).1).2 x.1
    (by rw [cachedEq ((cacheInvariant cache).2 rfl),alloc])
  have floor : w.last ≤ acknowledged w.last x result := by
    cases result <;> simp [acknowledged]; omega
  cases vis : firstVisible kept result with
  | false =>
    have pick : RestartChoice diff w.round x (firstVisible kept result) w.round := by
      rw [vis]; exact .hidden
    have hist := CrashRounds.reboot (removed := removed) w.history alloc policy run pick
    let u : World diff := ⟨_,_,_,hist⟩
    have mon : MonotoneRead w u := ⟨floor,RepeatedRecoveryCTL.same _⟩
    exact ⟨u,rfl,by simp [u],floor,le_rfl,imageOf u,mon,mon.ctl⟩
  | true =>
    obtain ⟨r,link,ready,bytes⟩ := visible vis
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
    have hist := CrashRounds.initial ready (by rw [link]; exact opened) all
    let u : World diff := ⟨_,_,_,hist⟩
    have above : acknowledged w.last x result ≤ u.last := by
      change _ ≤ r.head.val
      cases result <;> simp [acknowledged] <;> omega
    have mon : MonotoneRead w u := by
      refine ⟨le_trans floor above,?_,?_⟩
      · change w.round.head.val ≤ r.head.val
        omega
      · intro _
        change raw r.bytes.val = _
        rw [bytes]; rfl
    exact ⟨u,rfl,by simpa [u] using number,floor,above,by rw [← bytes]; exact imageOf u,mon,mon.ctl⟩

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
