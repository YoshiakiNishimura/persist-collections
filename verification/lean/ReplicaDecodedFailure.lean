import ReplicaBlockedRetry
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

variable {E : Type}

def bit : Option (replica.BarrierError E) → Option Bool
  | none => none
  | some (.Ordinary _) => some false
  | some (.Lost _) => some true

def payload : Option (replica.BarrierError E) → Option E
  | none => none
  | some (.Ordinary e) | some (.Lost e) => some e

theorem decodeSpec (e : Option (replica.BarrierError E)) :
    replica.decode_failure e = ok (classify (bit e),payload e) := by
  rcases e with _|(_|_) <;> simp [replica.decode_failure,classifySpec,bit,payload]

theorem ackIff (e : Option (replica.BarrierError E)) :
    replica.decode_failure e = ok (.Acknowledged,none) ↔ e = none := by
  rw [decodeSpec]
  rcases e with _|(_|_) <;> simp [bit,classify,payload]

-- The callback records the last failing operation, not the last operation.
def remember (op : replica.Barrier) (prev : Option replica.Barrier)
    (e : Option (replica.BarrierError E)) := do
  let (reply,cause) ← replica.decode_failure e
  ok (reply,if cause.isSome then some op else prev)

theorem rememberSpec (op : replica.Barrier) (prev : Option replica.Barrier)
    (e : Option (replica.BarrierError E)) :
    remember op prev e = ok (classify (bit e),match classify (bit e) with
      | .Acknowledged => prev
      | _ => some op) := by
  rcases e with _|(_|_) <;> simp [remember,decodeSpec,classify,payload,bit]

def DecodedSafe {s : Ledger diff} (a : IoCycle s) (event : Event) : Prop :=
  ∀ (T : Type) (e : Option (replica.BarrierError T)), bit e = a.error →
    ∀ head tag, cachedNext (roundGen diff s.now.world.round) false = some head →
    event = some (.Uncertain,tag) →
    ∃ l, (do let (reply,cause) ← replica.decode_failure e
             let result ← taggedRun a.cycle.request.toRequest head reply
             ok (result,cause)) = ok ((.Uncertain,l),payload e) ∧
      l.inner.2 = tag ∧ ∀ (α : Type) (io : Call → α → Result (Bool × α)) cs disk,
        (do let b ← replica.finish_failed l.inner.1.2 l.state
            retries io cs b disk) = ok ([],true,disk)

theorem decodeRetry {s : Ledger diff} {a : IoCycle s} {event}
    (safe : RetrySafe a event) : DecodedSafe a event := by
  intro T e h head tag alloc uncertain
  obtain ⟨l,run,eq,blocked⟩ := safe head tag alloc uncertain
  refine ⟨l,?_,eq,blocked⟩
  simp only [classifySpec] at run
  simp at run
  simp [decodeSpec,h,run]

theorem decodedCTL {s v : Ledger diff} {ops : List (IoPolicy diff)} {log}
    (run : Execution s (ops.map ioLower) log v) :
    ioRecords (fun u a e t =>
      DecodedSafe a (actualEvent (classify a.error) e) ∧ ReaderSafe u t) s ops log ∧
      ReaderSafe s v := by
  obtain ⟨checks,readers⟩ := retryCTL run
  refine ⟨?_,readers⟩
  clear run readers
  induction ops generalizing s log with
  | nil => cases log <;> exact checks
  | cons op rest ih =>
    cases log with
    | nil => exact checks
    | cons pair tail =>
      obtain ⟨event,t⟩ := pair
      obtain ⟨⟨safe,step⟩,more⟩ := checks
      exact ⟨⟨decodeRetry safe,step⟩,ih more⟩

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
