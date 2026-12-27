import ReplicaUpdateReceipt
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

inductive DiskCommand (s : Damaged diff) where
  | write (a : UpdateAfter s)
  | repair (a : UpdateAfter s)
  | fault (xs : List ByteFault) (bound : damageBudget s.origin (s.edits ++ xs))

abbrev OpPolicy (d : Bool) := (s : Damaged d) → DiskCommand s

inductive UnifiedRun : Damaged diff → List (OpPolicy diff) → List PublicStep →
    List (List ByteFault) → Damaged diff → Prop where
  | nil {s} : UnifiedRun s [] [] [] s
  | write {s u v p ps a e log bs} : p s = DiskCommand.write a → damageStep s a e u →
      UnifiedRun u ps log bs v →
      UnifiedRun s (p::ps) (⟨e,u.recovered.round.head.val,some a.request.bytes⟩::log) bs v
  | repair {s u v p ps a e log bs} : p s = DiskCommand.repair a → repairCarry s a e u →
      UnifiedRun u ps log bs v →
      UnifiedRun s (p::ps) (⟨e,u.recovered.round.head.val,none⟩::log) bs v
  | fault {s v p ps xs bound log bs} : p s = DiskCommand.fault xs bound →
      UnifiedRun (moreDamage s xs bound) ps log bs v →
      UnifiedRun s (p::ps) log (xs::bs) v

theorem unifiedTotal (s : Damaged diff) (ps : List (OpPolicy diff)) :
    ∃ log bs v, UnifiedRun s ps log bs v := by
  induction ps generalizing s with
  | nil => exact ⟨[],[],s,.nil⟩
  | cons p ps ih =>
    cases cmd : p s with
    | write a =>
      obtain ⟨e,u,h⟩ := damageTotal s a
      obtain ⟨log,bs,v,r⟩ := ih u
      exact ⟨_,bs,v,.write cmd h r⟩
    | repair a =>
      obtain ⟨e,u,h⟩ := repairCarryTotal s a
      obtain ⟨log,bs,v,r⟩ := ih u
      exact ⟨_,bs,v,.repair cmd h r⟩
    | fault xs bound =>
      obtain ⟨log,bs,v,r⟩ := ih (moreDamage s xs bound)
      exact ⟨log,_,v,.fault cmd r⟩

theorem unifiedInvariant {s v : Damaged diff} {ps log bs} (run : UnifiedRun s ps log bs v) :
    log.length + bs.length = ps.length ∧
    Receipts s.recovered.round.head.val (log.map PublicStep.reply) v.recovered.round.head.val ∧
    log.foldl advanceRead (readState s) = readState v ∧
    s.origin.image.ceiling ≤ v.origin.image.ceiling ∧
    (∀ k, k < s.origin.image.ceiling → v.disk k = overwrite s.disk bs.flatten k) ∧
    MonotoneRead s.recovered v.recovered := by
  induction run with
  | nil => exact ⟨rfl,.nil,rfl,le_rfl,fun _ _ => rfl,le_rfl,RepeatedRecoveryCTL.same _⟩
  | @write s u v p ps a e log bs _ h _ ih =>
    obtain ⟨len,rs,fold,up,stable,mon⟩ := ih
    obtain ⟨reply,step⟩ := updateFold h
    have hit : performs s u (.publish a) [] := ⟨rfl,e,h⟩
    obtain ⟨inc,frame⟩ := stepFrameD hit
    refine ⟨by simp only [List.length_cons]; omega,.cons reply rs,?_,le_trans inc up,?_,
      (damageSafety h).1.trans mon⟩
    · rw [List.foldl_cons,step,fold]
    · intro k hk
      exact (stable k (lt_of_lt_of_le hk inc)).trans (replayAt (frame k hk) _)
  | repair _ h _ ih =>
    obtain ⟨len,rs,fold,up,stable,mon⟩ := ih
    obtain ⟨reply,step⟩ := repairFold h
    obtain ⟨inc,frame,first⟩ := carrySafe h
    refine ⟨by simp only [List.length_cons]; omega,.cons reply rs,?_,le_trans inc up,?_,
      first.trans mon⟩
    · rw [List.foldl_cons,step,fold]
    · intro k hk
      exact (stable k (lt_of_lt_of_le hk inc)).trans (replayAt (frame k hk) _)
  | @fault s v p ps xs bound log bs _ _ ih =>
    obtain ⟨len,rs,fold,up,stable,mon⟩ := ih
    obtain ⟨disk,first,reading⟩ := damageMoreSpec s xs bound
    have eq : (moreDamage s xs bound).recovered.round.head.val = s.recovered.round.head.val :=
      congrArg (fun z => z.number) ((recoveredVersion (moreDamage s xs bound)).1.trans
        (recoveredVersion s).1.symm)
    have same : readState (moreDamage s xs bound) = readState s :=
      Prod.ext eq (readUnique reading).symm
    rw [eq] at rs
    rw [same] at fold
    refine ⟨by simp only [List.length_cons]; omega,rs,fold,up,?_,first.trans mon⟩
    intro k hk
    rw [stable k hk,disk]
    simp only [List.flatten_cons,overwrite,List.foldl_append]

theorem unifiedCTL {s v : Damaged diff} {ps log bs} (run : UnifiedRun s ps log bs v)
    (last : Nat) (floor : last ≤ s.recovered.round.head.val) :
    let ack := (log.map PublicStep.reply).foldl recordAck last
    last ≤ ack ∧ ack ≤ v.recovered.round.head.val ∧
    readsImage v.recovered (log.foldl advanceRead (readState s)).2 ∧
    AG (machine diff) (point v.recovered) (guarantee (machine diff) (version s.recovered)) := by
  obtain ⟨_,rs,fold,_,_,mon⟩ := unifiedInvariant run
  obtain ⟨lo,hi,_⟩ := ledgerBounds rs last floor
  rw [fold]
  exact ⟨lo,hi,imageOf _,mon.ctl⟩

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
