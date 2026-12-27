import ReplicaRepairCarry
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

inductive MaintenanceCommand (s : Damaged diff) where
  | repair (a : UpdateAfter s)
  | damage (xs : List ByteFault) (budget : damageBudget s.origin (s.edits ++ xs))

abbrev MaintenancePolicy (d : Bool) := (s : Damaged d) → MaintenanceCommand s

-- Keep the fault history separate from the public repair receipts.
inductive MaintenanceRun : Damaged diff → List (MaintenancePolicy diff) →
    List (Event × Nat) → List (List ByteFault) → Damaged diff → Prop where
  | nil {s} : MaintenanceRun s [] [] [] s
  | repair {s u v p ps a e rs batches} :
      p s = MaintenanceCommand.repair a → repairCarry s a e u →
      MaintenanceRun u ps rs batches v →
      MaintenanceRun s (p::ps) ((e,u.recovered.round.head.val)::rs) batches v
  | damage {s v p ps xs budget rs batches} :
      p s = MaintenanceCommand.damage xs budget →
      MaintenanceRun (moreDamage s xs budget) ps rs batches v →
      MaintenanceRun s (p::ps) rs (xs::batches) v

theorem maintenanceTotal (s : Damaged diff) (ps : List (MaintenancePolicy diff)) :
    ∃ rs batches v, MaintenanceRun s ps rs batches v := by
  induction ps generalizing s with
  | nil => exact ⟨[],[],s,.nil⟩
  | cons p ps ih =>
    cases cmd : p s with
    | repair a =>
      obtain ⟨e,u,h⟩ := repairCarryTotal s a
      obtain ⟨rs,bs,v,r⟩ := ih u
      exact ⟨_,bs,v,.repair cmd h r⟩
    | damage xs budget =>
      obtain ⟨rs,bs,v,r⟩ := ih (moreDamage s xs budget)
      exact ⟨rs,_,v,.damage cmd r⟩

theorem maintenanceInvariant {s v : Damaged diff} {ps rs bs}
    (run : MaintenanceRun s ps rs bs v) :
    rs.length + bs.length = ps.length ∧
    Receipts s.recovered.round.head.val rs v.recovered.round.head.val ∧
    s.origin.image.ceiling ≤ v.origin.image.ceiling ∧
    (∀ k, k < s.origin.image.ceiling → v.disk k = overwrite s.disk bs.flatten k) ∧
    v.recovered.round.bytes = s.recovered.round.bytes ∧ MonotoneRead s.recovered v.recovered := by
  induction run with
  | nil => exact ⟨rfl,.nil,le_rfl,fun _ _ => rfl,rfl,le_rfl,RepeatedRecoveryCTL.same _⟩
  | repair _ h _ ih =>
    obtain ⟨len,receipts,later,stable,bytes,mon⟩ := ih
    obtain ⟨up,frame,step⟩ := carrySafe h
    refine ⟨by simp only [List.length_cons]; omega,.cons (replySpec h.1) receipts,
      le_trans up later,?_,bytes.trans h.2.1,step.trans mon⟩
    intro k hk
    exact (stable k (lt_of_lt_of_le hk up)).trans (replayAt (frame k hk) _)
  | @damage s v p ps xs budget rs batches _ _ ih =>
    obtain ⟨len,receipts,later,stable,bytes,mon⟩ := ih
    obtain ⟨disk,step,reading⟩ := damageMoreSpec s xs budget
    have eq : (moreDamage s xs budget).recovered.round.head.val = s.recovered.round.head.val :=
      congrArg (fun z => z.number) ((recoveredVersion (moreDamage s xs budget)).1.trans
        (recoveredVersion s).1.symm)
    rw [eq] at receipts
    refine ⟨by simp only [List.length_cons]; omega,receipts,later,?_,
      bytes.trans (readUnique reading).symm,step.trans mon⟩
    intro k hk
    rw [stable k hk,disk]
    simp only [List.flatten_cons,overwrite,List.foldl_append]

theorem maintenanceCTL {s v : Damaged diff} {ps rs bs}
    (run : MaintenanceRun s ps rs bs v) (last : Nat) (floor : last ≤ s.recovered.round.head.val) :
    last ≤ rs.foldl recordAck last ∧ rs.foldl recordAck last ≤ v.recovered.round.head.val ∧
    readsImage v.recovered s.origin.world.round.bytes ∧
    AG (machine diff) (point v.recovered) (guarantee (machine diff) (version s.recovered)) := by
  obtain ⟨_,receipts,_,_,bytes,mon⟩ := maintenanceInvariant run
  obtain ⟨lo,hi,_⟩ := ledgerBounds receipts last floor
  have reading := imageOf v.recovered
  rw [bytes,(recoverySpec s).2.2.2.2.2.2.1] at reading
  exact ⟨lo,hi,reading,mon.ctl⟩

theorem maintenancePin {s v : Damaged diff} {ps rs bs}
    (run : MaintenanceRun s ps rs bs v)
    (budget : damageBudget s.origin (belowEdits s.origin.image.ceiling (s.edits ++ bs.flatten))) :
    pinRead s.origin v.disk := by
  let base := fun k => if k < s.origin.image.ceiling then s.origin.image.base.bytes k else v.disk k
  have preserved : Preserves s.origin.image base := fun _ hk => ite_eq_left hk
  have pin := damagedPin s.ready preserved.agrees _ budget
  unfold base at pin
  rw [overlayReplay] at pin
  have eq : (fun k => if k < s.origin.image.ceiling then
      overwrite s.origin.image.base.bytes (s.edits ++ bs.flatten) k else v.disk k) = v.disk := by
    funext k
    split
    · rename_i hk
      simp only [overwrite,List.foldl_append]
      exact ((maintenanceInvariant run).2.2.2.1 k hk).symm
    · rfl
  rwa [eq] at pin

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
