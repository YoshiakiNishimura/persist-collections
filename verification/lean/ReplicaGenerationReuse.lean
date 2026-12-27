import ReplicaUnifiedPrefix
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

def proposal (w : World diff) := cachedNext (roundGen diff w.round) false

theorem proposalIff (w : World diff) (n : Word) :
    proposal w = some n ↔ n.val = w.round.head.val + 1 := by
  have cache := (crashInvariant w.history).2.1
  have live := cacheInvariant cache
  have step (i : Word) (eq : proposal w = some i) : i.val = w.round.head.val + 1 :=
    (nextSpec live.1).2 i (by unfold proposal at eq; rw [cachedEq (live.2 rfl),eq])
  refine ⟨step n,?_⟩
  intro number
  cases alloc : proposal w with
  | none =>
    have top : w.round.head.val = U64.max := by
      simpa using (cacheBlocked cache).mp alloc
    have fit : n.val ≤ U64.max := by scalar_tac
    omega
  | some i => exact congrArg some (UScalar.eq_of_val_eq ((step i alloc).trans number.symm))

theorem noObservedReuse {s t : Damaged diff} {ps log bs} (run : UnifiedRun s ps log bs t)
    (n : Word) (alloc : proposal t.recovered = some n) :
    s.recovered.round.head.val < n.val ∧
    ∀ g ∈ s.recovered.generations, g.1.val < n.val := by
  have above : s.recovered.round.head.val ≤ t.recovered.round.head.val :=
    (unifiedInvariant run).2.2.2.2.2.2.1
  have fresh := (proposalIff _ _).mp alloc
  have lt : s.recovered.round.head.val < n.val := by omega
  have live := (cacheInvariant (crashInvariant s.recovered.history).2.1).1
  exact ⟨lt,fun g h => lt_of_le_of_lt ((ReplicaNamespace.invariant live).2.1 g h) lt⟩

theorem retryNumber {s t : Damaged diff} {a : UpdateAfter s} {tag n}
    (step : damageStep s a (some (.Uncertain,tag)) t)
    (attempt : proposal s.recovered = some n) :
    (proposal t.recovered = some n ↔ a.request.kept = false) ∧
    (a.request.kept = true → t.recovered.round.head = n ∧
      t.recovered.round.bytes = a.request.bytes) ∧
    (a.request.kept = false → t = s) := by
  have info := (updateOnDisk step).2
  obtain ⟨w,obs,_,post⟩ := step
  have head : t.recovered.round.head = w.round.head := by
    split at post
    · have link := (recoverySpec t).2.2.2.2.1
      rw [post.1] at link
      exact congrArg Prod.fst link
    · rw [post.1,post.2]
  have num := (observedHead obs).1
  have fresh := (proposalIff _ _).mp attempt
  cases kept : a.request.kept with
  | false =>
    simp [survives,firstVisible,kept] at post
    simp [post.1,attempt]
  | true =>
    change w.round.head.val = nextHead _ a.request.kept .Uncertain at num
    simp [nextHead,firstVisible,kept] at num
    have inc : t.recovered.round.head.val = s.recovered.round.head.val + 1 := by rw [head,num]
    have eq : t.recovered.round.head = n := UScalar.eq_of_val_eq (inc.trans fresh.symm)
    have different : proposal t.recovered ≠ some n := by rw [ne_eq,proposalIff]; omega
    rw [ite_eq_left inc] at info
    simp [different,eq,info]

theorem repairRetryNumber {s t : Damaged diff} {a : UpdateAfter s} {tag n}
    (step : repairCarry s a (some (.Uncertain,tag)) t)
    (attempt : proposal s.recovered = some n) :
    (proposal t.recovered = some n ↔ a.request.kept = false) ∧
    t.recovered.round.bytes = s.recovered.round.bytes := by
  refine ⟨?_,step.2.1⟩
  have obs := step.1
  have inc := (proposalIff _ _).mp attempt
  unfold RepairObservation WorldObservation at obs
  unfold proposal at attempt
  rw [attempt] at obs
  have num := obs.2.2.2.1
  change t.recovered.round.head.val =
    (if firstVisible a.request.kept .Uncertain then n.val else s.recovered.round.head.val) at num
  rw [proposalIff,num]
  cases a.request.kept <;> simp [firstVisible,inc]

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
