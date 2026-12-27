import ReplicaUniversal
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

theorem cycleObservation {s u : Ledger diff} {c e} (step : cycleStep s c e u) :
    observed c.request.toRequest e u.now.world ∧ u.readers = s.readers ∧
    u.pending.length ≤ s.pending.length + 1 := by
  rcases step with ⟨t,ext,hit,rfl⟩
  let a := enqueue s t ext
  let b := retry a c.identity (c.cleanup e) c.index
  obtain ⟨now,readers,release⟩ := retrySpec a c.identity (c.cleanup e) c.index
  change observed c.request.toRequest e b.now.world ∧ b.readers = s.readers ∧
    b.pending.length ≤ s.pending.length + 1
  have bound : a.pending.length ≤ s.pending.length + 1 := by
    simp only [a,enqueue]; split <;> simp
  refine ⟨by rw [show b.now = t from now]; exact hit,readers,?_⟩
  rcases release with eq|⟨_,size,_⟩
  · exact (show b = a from eq).symm ▸ bound
  · change b.pending.length + 1 = a.pending.length at size
    omega

def ReaderSafe (s u : Ledger diff) :=
  MonotoneRead s.now.world u.now.world ∧ u.readers = s.readers ∧
  (∀ p ∈ s.readers, Agrees p.2.image u.now.image.base.bytes) ∧
  AG (machine diff) (point u.now.world) (guarantee (machine diff) (version s.now.world))

theorem readerSafeOf {s u : Ledger diff}
    (mon : MonotoneRead s.now.world u.now.world) (eq : u.readers = s.readers) :
    ReaderSafe s u :=
  ⟨mon,eq,fun p hp => (u.valid p (List.mem_append_right _
    (eq.symm ▸ hp : p ∈ u.readers))).1,mon.ctl⟩

theorem ReaderSafe.trans {s u v : Ledger diff} (a : ReaderSafe s u) (b : ReaderSafe u v) :
    ReaderSafe s v := readerSafeOf (a.1.trans b.1) (b.2.1.trans a.2.1)

def ordered (s : Ledger diff) : List (Event × Ledger diff) → Prop
  | [] => True
  | (_,u)::rest => ReaderSafe s u ∧ (∀ e v, (e,v) ∈ rest → ReaderSafe u v) ∧ ordered u rest

theorem allExecutions {s v : Ledger diff} {actions log}
    (run : Execution s actions log v) :
    ReaderSafe s v ∧ log.length = actions.length ∧
    v.pending.length ≤ s.pending.length + actions.length ∧ ordered s log ∧
    ∀ e u, (e,u) ∈ log → ReaderSafe s u ∧ ReaderSafe u v := by
  induction run with
  | nil =>
    exact ⟨readerSafeOf ⟨le_rfl,RepeatedRecoveryCTL.same _⟩ rfl,rfl,by simp,by trivial,by simp⟩
  | cons step _ ih =>
    obtain ⟨hit,readers,size⟩ := cycleObservation step
    have first := readerSafeOf (observedMonotone hit) readers
    obtain ⟨final,len,bound,suffix,all⟩ := ih
    refine ⟨first.trans final,by simp [len],by simp only [List.length_cons]; omega,
      ⟨first,fun e u mem => (all e u mem).1,suffix⟩,?_⟩
    intro e u mem
    rcases List.mem_cons.mp mem with eq|later
    · cases eq; exact ⟨first,final⟩
    · obtain ⟨before,after⟩ := all e u later
      exact ⟨first.trans before,after⟩

theorem prefixBound {s v : Ledger diff} {actions log}
    (run : Execution s actions log v) (i : Nat) {e u} (atIndex : log[i]? = some (e,u)) :
    u.pending.length ≤ s.pending.length + (i+1) := by
  induction run generalizing i with
  | nil => simp at atIndex
  | cons step _ ih =>
    have size := (cycleObservation step).2.2
    cases i with
    | zero =>
      simp at atIndex
      obtain ⟨_,rfl⟩ := atIndex
      exact size
    | succ i =>
      have bound := ih i (by simpa using atIndex)
      omega

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
