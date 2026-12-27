import ReplicaPinMinimum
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

theorem originStepD {s t : Damaged diff} {c xs} (h : performs s t c xs) :
    t.origin = s.origin ∨ robust t.origin := by
  cases c with
  | corrupt ys b =>
    obtain ⟨_,rfl⟩ := h
    exact .inl rfl
  | publish a =>
    obtain ⟨_,e,w,_,_,post⟩ := h
    split at post
    · exact .inr post.2.1
    · exact .inl (congrArg Damaged.origin post.1)

theorem loggedSuffix {s t : Damaged diff} {ps log} (r : DRun s ps log t)
    (pre rest : Batches diff) (u : Damaged diff) (xs : List ByteFault)
    (eq : log = pre ++ (xs,u) :: rest) :
    DRun u (ps.drop (pre.length+1)) rest t ∧ (u.origin = s.origin ∨ robust u.origin) := by
  induction pre generalizing s ps log with
  | nil =>
    subst log
    cases r with
    | cons hit tail => exact ⟨tail,originStepD hit⟩
  | cons a pre ih =>
    cases r with
    | nil => simp at eq
    | cons hit tail =>
      obtain ⟨_,e⟩ := List.cons.inj eq
      obtain ⟨run,equal|valid⟩ := ih tail e
      · refine ⟨run,?_⟩
        rw [equal]
        exact originStepD hit
      · exact ⟨run,.inr valid⟩

def lifetimeCost (u : Damaged diff) (rest : Batches diff) :=
  damageCost (belowEdits u.origin.image.ceiling (historyD u rest))

theorem heldSuffix {s t : Damaged diff} {ps log} (r : DRun s ps log t)
    (pre rest : Batches diff) (u : Damaged diff) (xs : List ByteFault)
    (eq : log = pre ++ (xs,u) :: rest)
    (initial : u.origin = s.origin → independentSlots s.origin)
    (bound : lifetimeCost u rest ≤ lossLimit u.origin) :
    pinRead u.origin t.disk ∧
    AG (machine diff) (point t.recovered) (guarantee (machine diff) (version u.recovered)) ∧
    ∀ before after : Batches diff, rest = before ++ after →
      ∃ v qs, DRun u qs before v ∧
        ∀ k, pinRead u.origin (overwrite v.disk ((after.map Prod.fst).flatten.take k)) := by
  obtain ⟨run,valid⟩ := loggedSuffix r pre rest u xs eq
  have rows : independentSlots u.origin := by
    rcases valid with same | good
    · rw [same]; exact initial same
    · exact good.2
  have budget : damageBudget u.origin (belowEdits u.origin.image.ceiling (historyD u rest)) := by
    apply distinctEnough rows
    unfold lifetimeCost damageCost lossLimit at bound
    unfold distinctBudget
    have odd := oddWidthD u.origin.world.round.store.five
    omega
  refine ⟨lifetimePin run budget,(traceCTL run).1.ctl,?_⟩
  intro before after cut
  obtain ⟨v,qs,left,_,read⟩ := pinEveryCut run budget before after cut
  exact ⟨v,qs,left,read⟩

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
