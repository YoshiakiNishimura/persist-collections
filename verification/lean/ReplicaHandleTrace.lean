import ReplicaHandleAdapter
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

def reuse (l : replica.Latched CallbackState) : Result Bool := do
  let failed ← replica.finish_failed l.inner.1.2 l.state
  replica.handle_open failed

theorem taggedGuard {g x other good reply five outcome latch}
    (run : replica.publish (guarded (trackError (cacheReplies x other good reply)))
      ⟨((g,false),none),.Clear⟩ five = ok (outcome,latch)) :
    reuse latch = ok (allowed outcome) := by
  obtain ⟨r,state,tag,cb⟩ := callbackTotal g x (renameAdapter other (replyModel reply)) good five
  rw [taggedProjection,cb] at run
  simp at run
  obtain ⟨rfl,rfl⟩ := run
  cases r <;> cases reply <;> cases h : other .Retire <;>
    simp [reuse,taggedReturn,returned,replica.finish_failed,openSpec,allowed]

structure IoCycle (s : Ledger diff) where
  cycle : Cycle s
  error : Option Bool

def opOf {s : Ledger diff} (a : IoCycle s) : Operation s := ⟨a.cycle,classify a.error⟩

abbrev IoPolicy (diff : Bool) := (s : Ledger diff) → IoCycle s

def ioLower (p : IoPolicy diff) : Policy diff := fun s => lowerOp (opOf (p s))

def GuardedEvent {s : Ledger diff} (a : IoCycle s) (e : Event) : Prop :=
  match cachedNext (roundGen diff s.now.world.round) false,e with
  | none,none => (roundGen diff s.now.world.round).1.val = U64.max
  | some head,some (outcome,tag) =>
    ∃ latch, (do let reply ← replica.classify_reply a.error
                 taggedRun a.cycle.request.toRequest head reply) = ok (outcome,latch) ∧
      latch.inner.2 = tag ∧ reuse latch = ok (allowed outcome)
  | _,_ => False

theorem guardEvent {s : Ledger diff} {a : IoCycle s} {e}
    (hit : RawEvent (opOf a) e) : GuardedEvent a e := by
  unfold RawEvent at hit
  unfold GuardedEvent
  dsimp only [opOf] at hit
  cases alloc : cachedNext (roundGen diff s.now.world.round) false <;>
    rw [alloc] at hit <;> cases e <;> try exact hit
  rename_i pair
  obtain ⟨r,tag⟩ := pair
  obtain ⟨l,run,eq,_⟩ := hit
  refine ⟨l,?_,eq,?_⟩
  · simp [classifySpec,run]
  · unfold taggedRun at run
    dsimp only at run
    exact taggedGuard run

def ioRecords (check : (s : Ledger diff) → IoCycle s → Event → Ledger diff → Prop)
    (s : Ledger diff) : List (IoPolicy diff) → List (Event × Ledger diff) → Prop
  | [],[] => True
  | p::ps,(e,t)::log => check s (p s) e t ∧ ioRecords check t ps log
  | _,_ => False

theorem liftIo (check : (s : Ledger diff) → IoCycle s → Event → Ledger diff → Prop)
    (one : ∀ s (a : IoCycle s) e t, cycleStep s (lowerOp (opOf a)) e t → check s a e t)
    {s v : Ledger diff} {ops : List (IoPolicy diff)} {log}
    (run : Execution s (ops.map ioLower) log v) : ioRecords check s ops log := by
  induction ops generalizing s log with
  | nil => cases run; trivial
  | cons op rest ih =>
    cases run with
    | cons step tail => exact ⟨one s (op s) _ _ step,ih tail⟩

theorem guardsCTL {s v : Ledger diff} {ops : List (IoPolicy diff)} {log}
    (run : Execution s (ops.map ioLower) log v) :
    ioRecords (fun u a e t =>
      GuardedEvent a (actualEvent (classify a.error) e) ∧ ReaderSafe u t) s ops log ∧
      ReaderSafe s v := by
  refine ⟨liftIo _ ?_ run,(allExecutions run).1⟩
  intro u a e t step
  obtain ⟨hit,readers,_⟩ := cycleObservation step
  exact ⟨guardEvent (a := a) (rawStep (op := opOf a) step),
    readerSafeOf (observedMonotone hit) readers⟩

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
