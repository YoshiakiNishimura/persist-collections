import ReplicaWholeStepCTL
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

structure WholeState where
  number : Nat
  entries : List Gen
  current : Gen
  disk : DiskBytes
  base : Nat
  digest : PairDigest
  header : Buffer
  body : Buffer

def WholeState.Valid (s : WholeState) :=
  WholeHead s.number s.entries s.current s.disk s.base s.digest s.header s.body

-- Inputs and actual executions only. No post-state validity premise.
structure WholeRound (s : WholeState) where
  initial : Observation s.disk s.base s.current.2.1
  tails : List String
  listing : List RawEntry
  order : listing.Perm (baseline s.entries tails)
  dest : Gen
  pre : Buffer
  planned : planAfterOpen listing initial.rows s.digest .whole = ok (some (dest,pre))
  body : Buffer
  trailer : Array Std.U8 4#usize
  enc : replica.seal_trailer pairAdapter s.digest pre body = ok trailer
  attempt : Nat → Attempt
  base : Nat
  other : replica.Barrier → Bool
  outcome : replica.Outcome
  disk : DiskBytes
  run : replica.publish (diskPublisher pre body (Array.to_slice trailer) attempt base other)
    s.disk dest.2.1 = ok (outcome,disk)
  newId : Nat
  parent : Option Nat
  recoveredName : parent ∈ parentChoices newId outcome
  removed : Bool

namespace WholeRound
variable {s : WholeState} (a : WholeRound s)
def advanced := decide (a.parent = some a.newId)
def cut := cacheCut s.entries s.number a.dest a.advanced a.removed a.outcome
def finish : WholeState :=
  if a.advanced then
    ⟨a.cut.1,a.cut.2,a.dest,a.disk,a.base,s.digest,a.pre,a.body⟩
  else ⟨a.cut.1,a.cut.2,s.current,a.disk,s.base,s.digest,s.header,s.body⟩

theorem recorded :
    ∃ good dir, replica.publish (jointRecorder a.other good freshLife a.newId)
      (none,[none]) a.dest.2.1 = ok (a.outcome,dir) ∧ a.parent ∈ dir.2 ∧
      firstVisible a.advanced a.outcome = a.advanced := by
  obtain ⟨good,⟨saved,parents⟩,pub,choice⟩ := recordedParent a.run freshLife a.newId
  have mem : a.parent ∈ parents := by rw [(jointProjection pub).2.1]; exact a.recoveredName
  exact ⟨good,_,pub,mem,(choice a.parent mem).1⟩

theorem preserve (valid : s.Valid) :
    a.finish.Valid ∧ a.finish.number = s.number + (if a.advanced then 1 else 0) := by
  obtain ⟨_,_,_,_,visibility⟩ := a.recorded
  have step := wholeStep valid a.initial a.tails a.order a.planned a.enc a.run
    a.advanced a.removed visibility
  have fresh := (wholePlanSuccess valid a.initial a.tails a.order a.planned).2.1
  cases seen : a.advanced with
  | true =>
    have h := step.1 seen
    rw [finish,ite_eq_left seen]
    exact ⟨h,h.number.symm.trans fresh⟩
  | false =>
    have h := step.2 seen
    rw [finish,ite_eq_right (by simp [seen])]
    exact ⟨h,h.number.symm.trans (WholeHead.number valid)⟩
end WholeRound

inductive WholeTrace (start : WholeState) : List Bool → WholeState → Prop where
  | nil : WholeTrace start [] start
  | step {xs s} (prior : WholeTrace start xs s) (a : WholeRound s) :
      WholeTrace start (a.advanced :: xs) a.finish
  | exhausted {xs s} (prior : WholeTrace start xs s)
      (blocked : cachedNext s.current false = none) : WholeTrace start (false :: xs) s

theorem traceInvariant {start xs s} (init : start.Valid) (trace : WholeTrace start xs s) :
    s.Valid ∧ s.number = start.number + xs.count true ∧ s.number ≤ U64.max := by
  have bound : ∀ t : WholeState, t.Valid → t.number ≤ U64.max := by
    intro t valid
    rw [← WholeHead.number valid]
    scalar_tac
  induction trace with
  | nil => exact ⟨init,by simp,bound _ init⟩
  | step prior a ih =>
    obtain ⟨valid,num⟩ := a.preserve ih.1
    refine ⟨valid,?_,bound _ valid⟩
    rw [num,ih.2.1,List.count_cons]
    cases a.advanced <;> simp [Nat.add_assoc]
  | exhausted prior blocked ih => simpa using ih

theorem exhaustedOnly {s : WholeState} (valid : s.Valid) :
    cachedNext s.current false = none ↔ s.number = U64.max := by
  simpa using cacheBlocked (WholeHead.hist valid)

theorem noRoundAtLimit {s : WholeState} (valid : s.Valid) (limit : s.number = U64.max) :
    IsEmpty (WholeRound s) := by
  constructor
  intro a
  have alloc := (wholePlanSuccess valid a.initial a.tails a.order a.planned).1
  rw [(exhaustedOnly valid).mpr limit] at alloc
  contradiction

theorem traceReadable {start xs s} (init : WholeState.Valid start) (trace : WholeTrace start xs s)
    (o : Observation s.disk s.base s.current.2.1)
    (tails : List String) {es : List RawEntry} (order : es.Perm (baseline s.entries tails)) :
    openWhole es o.rows s.digest = ok (some (s.current,raw s.body.val)) :=
  WholeHead.opened (traceInvariant init trace).1 o tails order

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
