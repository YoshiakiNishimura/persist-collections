import ReplicaRepairSchedule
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

def repairCarry (s : Damaged diff) (a : UpdateAfter s) (e : Event) (t : Damaged diff) :=
  RepairObservation s a (worldBufferBound s.recovered) e t.recovered ∧
  t.recovered.round.bytes = s.recovered.round.bytes ∧
  (if survives a.request.kept e then
    robust t.origin ∧ t.edits = [] ∧ s.origin.image.ceiling ≤ t.origin.image.src.first ∧
    ∀ k, k < s.origin.image.ceiling → t.disk k = s.disk k
  else t = s)

theorem repairCarryTotal (s : Damaged diff) (a : UpdateAfter s) :
    ∃ e t, repairCarry s a e t := by
  have fits := worldBufferBound s.recovered
  cases alloc : cachedNext (roundGen diff s.recovered.round) false with
  | none =>
    have blocked := (cacheBlocked (crashInvariant s.recovered.history).2.1).mp alloc
    exact ⟨none,s,by simp [repairCarry,RepairObservation,WorldObservation,alloc,survives,
      show s.recovered.round.head.val = U64.max by simpa using blocked]⟩
  | some head =>
    let q := repairJob a head fits
    obtain ⟨_,_,unlinked⟩ := repairBinding a head fits (fun _ => ok ())
    obtain ⟨result,state,tag,cb⟩ := q.publishTotal s.recovered
    have st := (callbackReturn cb).2.2.2
    rw [st] at cb
    have out := (callbackSpec cb).2
    cases vis : firstVisible a.request.kept result with
    | false =>
      refine ⟨some (result,tag),s,?_,rfl,by simp [survives,vis]⟩
      unfold RepairObservation WorldObservation
      rw [alloc]
      refine ⟨cb,out,?_,?_,?_,?_⟩
      all_goals cases result <;> cases h : a.request.kept <;>
        simp [issued,damagedRequest,h,firstVisible,cacheCut,acknowledged] at vis ⊢
    | true =>
      obtain ⟨t,listing,gen,bytes,last,valid,first,stable⟩ := q.visibleBackingDisk s.recovered
        alloc a.request.policy a.request.blocks s.disk (fun j _ => unlinked 0 j)
        a.request.bad a.request.minority a.request.damage a.request.fault
        a.request.kept a.request.removed cb vis
      let u := resetDamage t valid
      obtain ⟨_,_,gens,base,link,_,data,_⟩ := recoverySpec u
      have number : u.recovered.round.head = head := congrArg Prod.fst (link.trans gen)
      have inc := (nextSpec (cacheInvariant (crashInvariant s.recovered.history).2.1).1).2 head
        (by rw [cachedEq ((cacheInvariant (crashInvariant s.recovered.history).2.1).2 rfl),alloc])
      have lower := (crashInvariant s.recovered.history).2.2.2
      refine ⟨some (result,tag),u,?_,data.trans bytes,?_⟩
      · unfold RepairObservation WorldObservation
        rw [alloc]
        refine ⟨cb,out,gens.trans listing,?_,?_,?_⟩
        · change _ = if firstVisible a.request.kept result then head.val else _
          rw [number,vis]; rfl
        · change _ ≤ acknowledged _ q.gen result
          have n : q.gen.1 = head := rfl
          cases result <;> simp [acknowledged,n]; omega
        · rw [base]
          change acknowledged _ q.gen result ≤ t.world.last
          have n : q.gen.1 = head := rfl
          change t.world.last = head.val at last
          cases result <;> simp [acknowledged,n,last] <;> omega
      · simp only [survives,vis,ite_true]
        refine ⟨valid,rfl,le_trans a.fresh ?_,fun k hk => stable k (lt_of_lt_of_le hk a.fresh)⟩
        change _ ≤ t.image.src.first
        rw [first]; omega

theorem carrySafe {s t : Damaged diff} {a e} (h : repairCarry s a e t) :
    s.origin.image.ceiling ≤ t.origin.image.ceiling ∧
    (∀ k, k < s.origin.image.ceiling → t.disk k = s.disk k) ∧
    MonotoneRead s.recovered t.recovered := by
  obtain ⟨obs,bytes,post⟩ := h
  have inc : s.recovered.round.head.val ≤ t.recovered.round.head.val := (replySpec obs).1
  have ack : s.recovered.last ≤ t.recovered.last := by
    unfold RepairObservation WorldObservation at obs
    split at obs
    · rw [obs.2]
    · exact le_trans obs.2.2.2.2.1 obs.2.2.2.2.2
    · contradiction
  have mon : MonotoneRead s.recovered t.recovered :=
    ⟨ack,inc,fun _ => by simp [version,bytes]⟩
  split at post
  · exact ⟨le_trans post.2.2.1 (Nat.le_add_right _ _),post.2.2.2,mon⟩
  · subst t; exact ⟨le_rfl,fun _ _ => rfl,mon⟩

abbrev CarryPolicy (d : Bool) := (s : Damaged d) → UpdateAfter s

inductive CarryRun : Damaged diff → List (CarryPolicy diff) → List (Event × Nat) →
    Damaged diff → Prop where
  | nil {s} : CarryRun s [] [] s
  | cons {s u t p ps e log} : repairCarry s (p s) e u → CarryRun u ps log t →
      CarryRun s (p::ps) ((e,u.recovered.round.head.val)::log) t

theorem carrySchedule (s : Damaged diff) (ps : List (CarryPolicy diff)) :
    ∃ log t, CarryRun s ps log t ∧ log.length = ps.length := by
  induction ps generalizing s with
  | nil => exact ⟨[],s,.nil,rfl⟩
  | cons p ps ih =>
    obtain ⟨e,u,h⟩ := repairCarryTotal s (p s)
    obtain ⟨log,t,r,len⟩ := ih u
    exact ⟨_,t,.cons h r,by simp [len]⟩

theorem carryInvariant {s t : Damaged diff} {ps log} (run : CarryRun s ps log t) :
    Receipts s.recovered.round.head.val log t.recovered.round.head.val ∧
    s.origin.image.ceiling ≤ t.origin.image.ceiling ∧
    (∀ k, k < s.origin.image.ceiling → t.disk k = s.disk k) ∧
    t.recovered.round.bytes = s.recovered.round.bytes ∧
    MonotoneRead s.recovered t.recovered := by
  induction run with
  | nil => exact ⟨.nil,le_rfl,fun _ _ => rfl,rfl,le_rfl,RepeatedRecoveryCTL.same _⟩
  | cons h _ ih =>
    obtain ⟨up,frame,mon⟩ := carrySafe h
    obtain ⟨rs,more,stable,bytes,late⟩ := ih
    exact ⟨.cons (replySpec h.1) rs,le_trans up more,
      fun k hk => (stable k (lt_of_lt_of_le hk up)).trans (frame k hk),
      bytes.trans h.2.1,mon.trans late⟩

theorem carryCTL {s t : Damaged diff} {ps log} (run : CarryRun s ps log t)
    (last : Nat) (floor : last ≤ s.recovered.round.head.val) :
    last ≤ log.foldl recordAck last ∧ log.foldl recordAck last ≤ t.recovered.round.head.val ∧
    readsImage t.recovered s.origin.world.round.bytes ∧ pinRead s.origin t.disk ∧
    AG (machine diff) (point t.recovered) (guarantee (machine diff) (version s.recovered)) := by
  obtain ⟨rs,_,stable,bytes,mon⟩ := carryInvariant run
  obtain ⟨lo,hi,_⟩ := ledgerBounds rs last floor
  have reading := imageOf t.recovered
  rw [bytes,(recoverySpec s).2.2.2.2.2.2.1] at reading
  refine ⟨lo,hi,reading,?_,mon.ctl⟩
  let base := fun k => if k < s.origin.image.ceiling then s.origin.image.base.bytes k else t.disk k
  have preserved : Preserves s.origin.image base := fun _ hk => ite_eq_left hk
  have pin := damagedPin s.ready preserved.agrees (belowEdits s.origin.image.ceiling s.edits)
    (by
      apply admissibleSub _ s.budget
      intro k hk
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hk
      exact List.mem_map.mpr ⟨x,(List.mem_filter.mp hx).1,rfl⟩)
  unfold base at pin
  rw [overlayReplay] at pin
  have eq : (fun k => if k < s.origin.image.ceiling then s.disk k else t.disk k) = t.disk := by
    funext k
    split
    · exact (stable k (by assumption)).symm
    · rfl
  rw [← eq]
  exact pin

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
