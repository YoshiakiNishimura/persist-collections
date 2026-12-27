import ReplicaPinnedDamage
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

def distinctBudget (s : Backed diff) (edits : List ByteFault) :=
  2 * (edits.map Prod.fst).dedup.length < (width s.world.round.store.five).val

theorem countDistinct (base : PartBacking) (mask ids : List Nat) (unique : ids.Nodup) :
    (ids.map (snapshotOf base mask).mark).count true ≤ mask.dedup.length := by
  have sub : mask ⊆ mask.dedup := fun _ h => List.mem_dedup.mpr h
  exact le_trans (countMono base sub ids) (inodeBound (snapshotOf base mask.dedup) ids unique)

theorem distinctEnough {s : Backed diff} (rows : independentSlots s)
    {edits : List ByteFault} (budget : distinctBudget s edits) : damageBudget s edits := by
  let mask := edits.map Prod.fst
  have bound (ids : List Nat) (unique : ids.Nodup) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (countDistinct s.image.base mask ids unique)) budget
  constructor
  · intro i hi
    exact bound _ (rows i hi)
  · have h := bound ((List.range (width s.world.round.store.five).val).map
        (fun i => s.image.src.first+i))
      (List.Nodup.map_on (fun i _ j _ => Nat.add_left_cancel) List.nodup_range)
    rw [List.map_map] at h
    exact h

def robust (s : Backed diff) := Renewable s ∧ independentSlots s

theorem robustCycle (s : Ledger diff) (c : Cycle s) :
    ∃ e v, cycleStep s c e v ∧
      (robust s.now ∨ v.now.world.round.head ≠ s.now.world.round.head → robust v.now) := by
  obtain ⟨e,t,hit,step,_,renew,unique⟩ := physicalStepRows s.now c.request
  let a := enqueue s t step
  let b := retry a c.identity (c.cleanup e) c.index
  have now : b.now = t := (retrySpec a c.identity (c.cleanup e) c.index).1
  refine ⟨e,applyReuse b c.changes c.cut,⟨t,step,hit,rfl⟩,?_⟩
  intro prior
  change robust s.now ∨ b.now.world.round.head ≠ s.now.world.round.head at prior
  suffices h : robust b.now from ⟨reuseRenewable _ _ _ h.1,h.2⟩
  rw [now] at prior ⊢
  exact ⟨renew (prior.imp_left And.left),unique (prior.imp_left And.right)⟩

theorem robustExecution (s : Ledger diff) (actions : List (Policy diff)) :
    ∃ log t, Execution s actions log t ∧ ReaderSafe s t ∧
      (robust s.now ∨ t.now.world.round.head ≠ s.now.world.round.head →
        ∀ edits, distinctBudget t.now edits → ∀ k,
          diskRead s.now.world.round.head t.now (edits.take k)) := by
  suffices h : ∃ log t, Execution s actions log t ∧
      (robust s.now ∨ t.now.world.round.head ≠ s.now.world.round.head → robust t.now) by
    obtain ⟨log,t,run,post⟩ := h
    refine ⟨log,t,run,(allExecutions run).1,?_⟩
    intro prior edits bound k
    obtain ⟨ready,rows⟩ := post prior
    exact (everyDamageCut run ready edits (distinctEnough rows bound) k).2
  induction actions generalizing s with
  | nil => exact ⟨[],s,.nil s,fun h => h.resolve_right (fun ne => ne rfl)⟩
  | cons act rest ih =>
    obtain ⟨e,u,step,one⟩ := robustCycle s (act s)
    obtain ⟨log,v,tail,more⟩ := ih u
    refine ⟨_,v,.cons step tail,?_⟩
    intro prior
    apply more
    by_cases eq : v.now.world.round.head = u.now.world.round.head
    · rw [eq] at prior
      exact Or.inl (one prior)
    · exact Or.inr eq

theorem oneSharedInode {s t : Ledger diff} {actions log}
    (run : Execution s actions log t) (ready : robust t.now)
    (edits : List ByteFault) (one : (edits.map Prod.fst).dedup.length ≤ 1) (k : Nat) :
    diskRead s.now.world.round.head t.now (edits.take k) ∧
    ∀ p ∈ s.readers, robust p.2 →
      pinRead p.2 (overwrite t.now.image.base.bytes (edits.take k)) := by
  have bound {d} (x : Backed d) (valid : robust x) : damageBudget x edits := by
    apply distinctEnough valid.2
    refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 one) ?_
    cases x.world.round.store.five <;> decide
  obtain ⟨_,read,pins⟩ := sharedDamage run ready.1 edits (bound _ ready) k
  exact ⟨read,fun p hp h => pins p hp h.1 (bound _ h)⟩

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
