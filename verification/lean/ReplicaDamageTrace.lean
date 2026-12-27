import ReplicaDamagedStep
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

def moreDamage (s : Damaged diff) (xs : List ByteFault)
    (h : damageBudget s.origin (s.edits ++ xs)) : Damaged diff :=
  ⟨s.origin,s.ready,s.edits ++ xs,h⟩

theorem damageMoreSpec (s : Damaged diff) (xs : List ByteFault) (h) :
    let t := moreDamage s xs h
    t.disk = overwrite s.disk xs ∧ MonotoneRead s.recovered t.recovered ∧
    readsImage t.recovered s.recovered.round.bytes := by
  intro t
  refine ⟨by simp [t,moreDamage,Damaged.disk,overwrite,List.foldl_append],?_,?_⟩
  · unfold MonotoneRead
    rw [(recoveredVersion t).1,(recoveredVersion s).1,
        (recoveredVersion t).2,(recoveredVersion s).2]
    exact ⟨le_rfl,RepeatedRecoveryCTL.same _⟩
  · have b : t.recovered.round.bytes = s.recovered.round.bytes :=
      (recoverySpec t).2.2.2.2.2.2.1.trans (recoverySpec s).2.2.2.2.2.2.1.symm
    rw [← b]; exact imageOf _

inductive DamageCommand (s : Damaged diff) where
  | publish (a : UpdateAfter s)
  | corrupt (xs : List ByteFault) (h : damageBudget s.origin (s.edits ++ xs))

abbrev PolicyD (d : Bool) := (s : Damaged d) → DamageCommand s

def performs (s : Damaged diff) (t : Damaged diff) : DamageCommand s → List ByteFault → Prop
  | .publish a, xs => xs = [] ∧ ∃ e, damageStep s a e t
  | .corrupt ys h, xs => xs = ys ∧ t = moreDamage s ys h

inductive DRun : Damaged diff → List (PolicyD diff) →
    List (List ByteFault × Damaged diff) → Damaged diff → Prop where
  | nil {s} : DRun s [] [] s
  | cons {s u t p ps xs log} : performs s u (p s) xs → DRun u ps log t →
      DRun s (p :: ps) ((xs,u)::log) t

theorem damageSchedule (s : Damaged diff) (ps : List (PolicyD diff)) :
    ∃ log t, DRun s ps log t ∧ log.length = ps.length := by
  induction ps generalizing s with
  | nil => exact ⟨[],s,.nil,rfl⟩
  | cons p ps ih =>
    have step : ∃ xs u, performs s u (p s) xs := by
      cases p s with
      | publish a =>
        obtain ⟨e,u,hit⟩ := damageTotal s a
        exact ⟨[],u,rfl,e,hit⟩
      | corrupt xs h => exact ⟨xs,moreDamage s xs h,rfl,rfl⟩
    obtain ⟨xs,u,hit⟩ := step
    obtain ⟨log,t,run,len⟩ := ih u
    exact ⟨_,t,.cons hit run,by simp [len]⟩

theorem performsMono {s t : Damaged diff} {c xs} (h : performs s t c xs) :
    MonotoneRead s.recovered t.recovered := by
  cases c with
  | publish a =>
    obtain ⟨_,e,hit⟩ := h
    exact (damageSafety hit).1
  | corrupt ys b =>
    obtain ⟨_,rfl⟩ := h
    exact (damageMoreSpec s ys b).2.1

theorem traceCTL {s t : Damaged diff} {ps log} (r : DRun s ps log t) :
    MonotoneRead s.recovered t.recovered ∧ ∀ xs u, (xs,u) ∈ log →
      MonotoneRead s.recovered u.recovered ∧ MonotoneRead u.recovered t.recovered ∧
      AG (machine diff) (point u.recovered) (guarantee (machine diff) (version s.recovered)) := by
  induction r with
  | nil => exact ⟨⟨le_rfl,RepeatedRecoveryCTL.same _⟩,by simp⟩
  | cons hit _ ih =>
    have first := performsMono hit
    refine ⟨first.trans ih.1,?_⟩
    intro xs u mem
    rcases List.mem_cons.mp mem with eq | later
    · cases eq
      exact ⟨first,ih.1,first.ctl⟩
    · obtain ⟨a,b,_⟩ := ih.2 xs u later
      exact ⟨first.trans a,b,(first.trans a).ctl⟩

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
