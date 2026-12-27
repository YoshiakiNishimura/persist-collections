import ReplicaRepairResolved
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

theorem updateReceipt {w u : World diff} {q : Request w} {e}
    (obs : observed q e u) :
    receipt w.round.head.val (e,u.round.head.val) ∧
    (u.round.head.val = w.round.head.val + 1 ↔ survives q.kept e = true) := by
  cases e with
  | none =>
    unfold observed at obs
    cases alloc : cachedNext (roundGen diff w.round) false <;> rw [alloc] at obs
    · rw [obs.2]; simp [receipt,replied,survives]
    · contradiction
  | some pair =>
    obtain ⟨r,tag⟩ := pair
    have num := (observedHead obs).1
    unfold observed at obs
    cases alloc : cachedNext (roundGen diff w.round) false <;> rw [alloc] at obs
    · contradiction
    simp only at obs
    rw [num,← obs.2.1]
    cases tag with
    | none => simp [receipt,replied,returnsError,tagOutcome,firstVisible,nextHead,survives]
    | some op =>
      cases op <;> cases q.kept <;>
        simp [receipt,replied,returnsError,tagOutcome,firstVisible,nextHead,survives]

theorem updateOnDisk {s t : Damaged diff} {a e} (step : damageStep s a e t) :
    receipt s.recovered.round.head.val (e,t.recovered.round.head.val) ∧
    t.recovered.round.bytes =
      (if t.recovered.round.head.val = s.recovered.round.head.val + 1 then a.request.bytes
       else s.recovered.round.bytes) := by
  have bytes := (readUnique (damageSafety step).2).symm
  obtain ⟨w,obs,_,post⟩ := step
  have head : t.recovered.round.head = w.round.head := by
    split at post
    · have link := (recoverySpec t).2.2.2.2.1
      rw [post.1] at link
      exact congrArg Prod.fst link
    · rw [post.1,post.2]
  obtain ⟨reply,vis⟩ := updateReceipt obs
  rw [head,if_congr vis rfl rfl]
  exact ⟨reply,bytes⟩

structure PublicStep where
  event : Event
  head : Nat
  -- None means repair. An empty payload remains a real write.
  update : Option Buffer

def PublicStep.reply (x : PublicStep) := (x.event,x.head)

def advanceRead (state : Nat × Buffer) (x : PublicStep) :=
  (x.head,if x.head = state.1 + 1 then x.update.getD state.2 else state.2)

def readState (s : Damaged diff) := (s.recovered.round.head.val,s.recovered.round.bytes)

theorem updateFold {s t : Damaged diff} {a e} (step : damageStep s a e t) :
    let x : PublicStep := ⟨e,t.recovered.round.head.val,some a.request.bytes⟩
    receipt (readState s).1 x.reply ∧ advanceRead (readState s) x = readState t := by
  obtain ⟨r,bytes⟩ := updateOnDisk step
  exact ⟨r,Prod.ext rfl bytes.symm⟩

theorem repairFold {s t : Damaged diff} {a e} (step : repairCarry s a e t) :
    let x : PublicStep := ⟨e,t.recovered.round.head.val,none⟩
    receipt (readState s).1 x.reply ∧ advanceRead (readState s) x = readState t := by
  refine ⟨replySpec step.1,?_⟩
  unfold advanceRead
  split <;> exact Prod.ext rfl step.2.1.symm

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
