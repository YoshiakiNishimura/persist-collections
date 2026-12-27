import ReplicaBootMedia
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

def stageBinding (parent : Option Nat) : Option Nat → Option Nat
  | none => parent
  | some k => some (freshLife k)

theorem stageChoice {parent new r} :
    (∀ k, stageBinding parent k ∈ jointHistory (acceptedHistory freshLife new r) [] k) ↔
      parent ∈ parentChoices new r := by
  refine ⟨fun h => h none,fun h k => ?_⟩
  cases k with
  | none => exact h
  | some k => simp [stageBinding,jointHistory,acceptedHistory,stageBarrier]
theorem bootAlternatives {pre body a attempt base five disk f other r limit}
    (kind : UnitKind) (named : raw pre.val = ReplicaName.name (firstGen five kind))
    (enc : replica.seal_trailer pairAdapter f pre body = ok a)
    (run : replica.publish (diskPublisher pre body (Array.to_slice a) attempt base
      (checkedStage pre.len body.len limit other)) freshStage five = ok (r,disk))
    (accepted : r ≠ .Rejected)
    (junk : Nat → Item) (fault : Nat → ReplicaSize.Row) (tails : List String) :
    let x := firstGen five kind
    let proof := EnvelopeRead five (bootRows disk base five junk fault) f pre body
    let visible := baseline [x] tails
    let hidden := baseline [] tails
    (BootEpoch ⟨r,visible,x,proof⟩ ∧ BootPresent visible x ∧ proof) ∧
    (r = .Uncertain → BootEpoch ⟨r,hidden,x,proof⟩ ∧ BootAbsent hidden) := by
  have yes : some 1 ∈ parentChoices 1 r := by
    cases r <;> simp_all [parentChoices]
  have kept := damagedEpoch kind named enc run accepted (new := 1) (stageBinding (some 1))
    tails (es := baseline [firstGen five kind] tails)
    (by cases r <;> simp_all [acceptedPhase,firstNamespace,stageBinding])
    [] (by simp) (stageChoice.mpr yes) junk fault
  have present : BootPresent (baseline [firstGen five kind] tails) (firstGen five kind) :=
    ⟨firstRetry five kind true tails (.refl _),firstScan five kind true tails (.refl _)⟩
  refine ⟨⟨kept,present,?_⟩,?_⟩
  · rcases resolveEpoch kept with h | h
    · exact False.elim (exclusiveBoot present h.2)
    · exact h.2.2.1
  · intro uncertain
    subst r
    have lost := damagedEpoch kind named enc run accepted (new := 1) (stageBinding none)
      tails (es := baseline [] tails) (by simp [acceptedPhase,firstNamespace,stageBinding])
      [] (by simp) (stageChoice.mpr (by simp [parentChoices])) junk fault
    exact ⟨lost,⟨tails,.refl _⟩,firstRetry five kind false tails (.refl _),
      firstScan five kind false tails (.refl _)⟩

theorem rollbackWitness {lost kept : BootEvent} (rollback : BootEpoch lost)
    (empty : BootAbsent lost.listing) (terminal : BootEpoch kept) (n : Nat) :
    RescannedChain (List.replicate n lost) kept := by
  induction n generalizing kept with
  | zero => exact .first terminal
  | succ n ih =>
    rw [List.replicate_succ]
    exact .retry (ih rollback) (.same _) empty.2.1 terminal

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
