import ReplicaVisibleDisk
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

structure Damaged (diff : Bool) where
  origin : Backed diff
  ready : Renewable origin
  edits : List ByteFault
  budget : damageBudget origin edits

def Damaged.disk (s : Damaged diff) := overwrite s.origin.image.base.bytes s.edits

def Damaged.recovered (s : Damaged diff) := (recoverDamaged s.origin s.ready s.edits s.budget).choose

theorem recoverySpec (s : Damaged diff) : damageWorld s.origin s.edits s.recovered :=
  (recoverDamaged s.origin s.ready s.edits s.budget).choose_spec

theorem cleanBudget (s : Backed diff) : damageBudget s [] := by
  have none (ids : List Nat) :
      (ids.map (snapshotOf s.image.base []).mark).count true = 0 := by
    induction ids with
    | nil => rfl
    | cons x xs ih => simp [Inodes.mark,snapshotOf] at ih ⊢; exact ih
  have pos : 0 < (width s.world.round.store.five).val := by
    cases s.world.round.store.five <;> decide
  constructor
  · intro i hi
    change 2 * ((blockRow _ _ _ _).map (snapshotOf s.image.base []).mark).count true < _
    rw [none]; exact pos
  · have h := none ((List.range (width s.world.round.store.five).val).map
      (fun i => s.image.src.first+i))
    simp only [List.map_map,Function.comp_def] at h
    change 2 * localFaults (snapshotOf s.image.base []) s.image.src.first _ < _
    unfold localFaults
    rw [h]; exact pos

def resetDamage (t : Backed diff) (h : robust t) : Damaged diff :=
  ⟨t,h.1,[],cleanBudget t⟩

structure UpdateAfter (s : Damaged diff) where
  request : Request s.recovered
  fresh : s.origin.image.ceiling ≤ request.blocks.floor

def issued {s : Damaged diff} (a : UpdateAfter s) :=
  damagedRequest s.origin s.edits a.request

def survives (kept : Bool) : Event → Bool
  | none => false
  | some (r,_) => firstVisible kept r

def damageStep (s : Damaged diff) (a : UpdateAfter s) (e : Event) (t : Damaged diff) : Prop :=
  ∃ w, observed (issued a) e w ∧ Reach (machine diff) (point s.recovered) (point w) ∧
    (if survives a.request.kept e then
      t.origin.world = w ∧ robust t.origin ∧ t.edits = [] ∧
      s.origin.image.ceiling ≤ t.origin.image.src.first ∧
      ∀ k, k < s.origin.image.ceiling → t.disk k = s.disk k
    else t = s ∧ w = s.recovered)

theorem damageTotal (s : Damaged diff) (a : UpdateAfter s) :
    ∃ e t, damageStep s a e t := by
  obtain ⟨e,u,hit,path⟩ := total (issued a)
  have facts := hit
  unfold observed at facts
  cases alloc : cachedNext (roundGen diff s.recovered.round) false <;> rw [alloc] at facts
  · cases e with
    | some _ => contradiction
    | none => exact ⟨none,s,u,hit,path,by simp [survives,facts.2]⟩
  · cases e with
    | none => contradiction
    | some pair =>
      obtain ⟨r,tag⟩ := pair
      simp only at facts
      cases shown : firstVisible a.request.kept r with
      | true =>
        obtain ⟨t,event,reach,valid,_,above,stable⟩ :=
          visibleDisk (issued a) alloc facts.1 shown
        refine ⟨some (r,tag),resetDamage t valid,t.world,event,reach,?_⟩
        simp only [survives,shown,ite_true]
        exact ⟨rfl,valid,rfl,le_trans a.fresh above,fun k hk =>
          stable k (lt_of_lt_of_le hk a.fresh)⟩
      | false =>
        refine ⟨some (r,tag),s,s.recovered,?_,.refl,by simp [survives,shown]⟩
        unfold observed
        rw [alloc]
        refine ⟨facts.1,facts.2.1,?_,?_,?_⟩
        all_goals
          change firstVisible (issued a).kept r = false at shown
          cases r <;> cases h : (issued a).kept <;>
            simp [h,firstVisible,cacheCut,acknowledged] at shown ⊢

theorem protectedStage {s : Damaged diff} (a : UpdateAfter s)
    {head p os xs final} (steps : PartSteps a.request.blocks.toPartPaths a.request.d
      head p os 0 xs (beginStage s.disk) final) :
    ∀ k, k < s.origin.image.ceiling → final.bytes k = s.disk k := by
  intro k hk
  exact (blockFrame steps).1 k (by simpa using lt_of_lt_of_le hk a.fresh)

theorem recoveredVersion (s : Damaged diff) :
    version s.recovered = version s.origin.world ∧ s.recovered.last = s.origin.world.last := by
  obtain ⟨_,_,_,last,g,_,bytes,_⟩ := recoverySpec s
  have head : s.recovered.round.head = s.origin.world.round.head := congrArg Prod.fst g
  exact ⟨by simp [version,head,bytes],last⟩

theorem damageSafety {s t : Damaged diff} {a e} (step : damageStep s a e t) :
    MonotoneRead s.recovered t.recovered ∧
    readsImage t.recovered (if survives a.request.kept e then a.request.bytes
      else s.recovered.round.bytes) := by
  obtain ⟨w,hit,_,post⟩ := step
  have mon := observedMonotone hit
  have read := imageOf t.recovered
  split at post
  · rename_i visible
    have eq := post.1
    have bytes : w.round.bytes = a.request.bytes := by
      unfold observed at hit
      cases alloc : cachedNext (roundGen diff s.recovered.round) false <;> rw [alloc] at hit
      all_goals cases e <;> try contradiction
      rename_i pair
      obtain ⟨r,tag⟩ := pair
      change firstVisible (issued a).kept r = true at visible
      simp only at hit
      rw [hit.2.2.2.2,visible]
      rfl
    have b := (recoverySpec t).2.2.2.2.2.2.1
    rw [eq,bytes] at b
    rw [b] at read
    unfold MonotoneRead
    rw [(recoveredVersion t).1,(recoveredVersion t).2,eq]
    exact ⟨mon,by simpa [visible] using read⟩
  · rename_i hidden
    obtain ⟨rfl,rfl⟩ := post
    exact ⟨mon,by simpa [hidden] using read⟩

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
