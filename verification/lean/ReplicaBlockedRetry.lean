import ReplicaHandleTrace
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

inductive Failure (α : Type) where
  | ordinary (cause : α)
  | lost (cause : α)

def errorBit {α} : Failure α → Bool
  | .ordinary _ => false
  | .lost _ => true

theorem independent {α β} (f : α → β) (e : Failure α) :
    replica.classify_reply (some (errorBit (match e with
      | .ordinary c => Failure.ordinary (f c)
      | .lost c => Failure.lost (f c)))) =
    replica.classify_reply (some (errorBit e)) := by
  cases e <;> rfl

inductive Call where
  | read
  | publish

-- A successful dispatch may change both the flag and the device.
def retries {α : Type} (io : Call → α → Result (Bool × α)) :
    List Call → Bool → α → Result (List Call × Bool × α)
  | [], b, disk => ok ([],b,disk)
  | c::cs, b, disk => do
    let ready ← replica.handle_open b
    if ready then
      let (b',disk') ← io c disk
      let (log,final) ← retries io cs b' disk'
      ok (c::log,final)
    else retries io cs b disk

theorem noDispatch {α} (io : Call → α → Result (Bool × α)) (cs : List Call) (disk : α) :
    retries io cs true disk = ok ([],true,disk) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [retries,openSpec,ih]

theorem noRetry {l : replica.Latched CallbackState} (blocked : reuse l = ok false)
    {α} (io : Call → α → Result (Bool × α)) (cs : List Call) (disk : α) :
    (do let b ← replica.finish_failed l.inner.1.2 l.state
        retries io cs b disk) = ok ([],true,disk) := by
  unfold reuse at blocked
  have h := finishSpec (⟨l.inner.1,l.state⟩ : replica.Latched CacheState)
  dsimp only at h
  rw [h] at blocked ⊢
  cases b : (finishLatch (⟨l.inner.1,l.state⟩ : replica.Latched CacheState)).2 <;>
    simp [b,openSpec,noDispatch] at blocked ⊢

def RetrySafe {s : Ledger diff} (a : IoCycle s) (e : Event) : Prop :=
  ∀ head tag, cachedNext (roundGen diff s.now.world.round) false = some head →
    e = some (.Uncertain,tag) →
    ∃ l, (do let reply ← replica.classify_reply a.error
             taggedRun a.cycle.request.toRequest head reply) = ok (.Uncertain,l) ∧
      l.inner.2 = tag ∧ ∀ (α : Type) (io : Call → α → Result (Bool × α)) cs disk,
        (do let b ← replica.finish_failed l.inner.1.2 l.state
            retries io cs b disk) = ok ([],true,disk)

theorem retryCTL {s v : Ledger diff} {ops : List (IoPolicy diff)} {log}
    (run : Execution s (ops.map ioLower) log v) :
    ioRecords (fun u a e t =>
      RetrySafe a (actualEvent (classify a.error) e) ∧ ReaderSafe u t) s ops log ∧
      ReaderSafe s v := by
  refine ⟨liftIo _ ?_ run,(allExecutions run).1⟩
  intro u a e t step
  obtain ⟨hit,readers,_⟩ := cycleObservation step
  refine ⟨?_,readerSafeOf (observedMonotone hit) readers⟩
  intro head tag alloc uncertain
  have guard := guardEvent (a := a) (rawStep (op := opOf a) step)
  change GuardedEvent a (actualEvent (classify a.error) e) at guard
  unfold GuardedEvent at guard
  rw [alloc,uncertain] at guard
  obtain ⟨l,eq,tagged,blocked⟩ := guard
  exact ⟨l,eq,tagged,fun _ => noRetry blocked⟩

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
