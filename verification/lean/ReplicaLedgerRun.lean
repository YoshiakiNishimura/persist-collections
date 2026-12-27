import ReplicaLedger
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

def unchangedImage (s t : Backed diff) : Prop :=
  s.world.round = t.world.round ∧ footprint s.image = footprint t.image

def enqueue (s : Ledger diff) (t : Backed diff) (step : ExtendsDisk s.now t) : Ledger diff where
  now := t
  pending := if unchangedImage s.now t then s.pending else s.now :: s.pending
  readers := s.readers
  valid := by
    split
    · exact passPins s.valid step
    · intro p hp
      simp only [tagged,List.map_cons,List.cons_append] at hp
      rcases List.mem_cons.mp hp with rfl|tail
      · exact ⟨step.1.agrees,step.2⟩
      · exact passPins s.valid step p tail

theorem enqueueProtects (s : Ledger diff) (t : Backed diff) (step : ExtendsDisk s.now t)
    (k : Nat) (old : k ∈ footprint s.now.image) :
    available (enqueue s t step).inventory.all k ≠ true := by
  intro free
  obtain ⟨current,pending,_⟩ := (ledgerFree _ _).mp free
  by_cases eq : unchangedImage s.now t
  · exact current (eq.2 ▸ old : k ∈ footprint t.image)
  · exact pending s.now (by simp [enqueue,eq]) old

def applyReuse (s : Ledger diff) (edits : List Change) (cut : Nat) : Ledger diff where
  now := (refresh s.inventory edits cut).current
  pending := s.pending
  readers := s.readers
  valid := (refresh s.inventory edits cut).valid

structure Cycle (s : Ledger diff) where
  request : Input s.now
  identity : Gen → DirKey
  cleanup : Event → Sweep
  index : Nat
  changes : List Change
  cut : Nat

def cycleStep (s : Ledger diff) (c : Cycle s) (e : Event) (v : Ledger diff) :=
  ∃ (t : Backed diff) (step : ExtendsDisk s.now t),
    observed c.request.toRequest e t.world ∧
    v = applyReuse (retry (enqueue s t step) c.identity (c.cleanup e) c.index) c.changes c.cut

theorem cycleTotal (s : Ledger diff) (c : Cycle s) :
    ∃ e v, cycleStep s c e v ∧ SafeFrom s.now.world v.now.world ∧
      v.readers = s.readers ∧ v.pending.length ≤ s.pending.length + 1 := by
  obtain ⟨e,t,hit,step,path⟩ := physicalStep s.now c.request
  let a := enqueue s t step
  let b := retry a c.identity (c.cleanup e) c.index
  obtain ⟨now,readers,release⟩ := retrySpec a c.identity (c.cleanup e) c.index
  refine ⟨e,applyReuse b c.changes c.cut,⟨t,step,hit,rfl⟩,?_,readers,?_⟩
  · change SafeFrom s.now.world b.now.world
    rw [show b.now = t from now]
    exact concatenate path .refl
  · have bound : a.pending.length ≤ s.pending.length + 1 := by
      simp only [a,enqueue]; split <;> simp
    change b.pending.length ≤ s.pending.length + 1
    rcases release with eq|⟨_,size,_⟩
    · exact (show b = a from eq).symm ▸ bound
    · change b.pending.length + 1 = a.pending.length at size
      omega

abbrev Policy (diff : Bool) := (s : Ledger diff) → Cycle s

inductive Execution : Ledger diff → List (Policy diff) → List (Event × Ledger diff) →
    Ledger diff → Prop where
  | nil (s) : Execution s [] [] s
  | cons {s u v e rest log} {act : Policy diff}
      (step : cycleStep s (act s) e u) (tail : Execution u rest log v) :
      Execution s (act :: rest) ((e,u)::log) v

theorem cycles (s : Ledger diff) (actions : List (Policy diff)) :
    ∃ log v, Execution s actions log v ∧ log.length = actions.length ∧
      SafeFrom s.now.world v.now.world ∧ v.readers = s.readers ∧
      v.pending.length ≤ s.pending.length + actions.length ∧
      ∀ e u, (e,u) ∈ log → SafeFrom s.now.world u.now.world ∧ u.readers = s.readers ∧
        ∀ p ∈ s.readers, Agrees p.2.image u.now.image.base.bytes := by
  induction actions generalizing s with
  | nil => exact ⟨[],s,.nil s,rfl,repeatedCuts .refl,rfl,by simp,by simp⟩
  | cons act rest ih =>
    obtain ⟨e,u,hit,path,same,size⟩ := cycleTotal s (act s)
    obtain ⟨log,v,tail,len,final,readers,bound,all⟩ := ih u
    refine ⟨(e,u)::log,v,.cons hit tail,by simp [len],concatenate path.1 final.1,
      readers.trans same,by simp only [List.length_cons]; omega,?_⟩
    intro event t mem
    rcases List.mem_cons.mp mem with eq|later
    · cases eq
      exact ⟨path,same,fun p hp => (u.valid p (List.mem_append_right _
        (same.symm ▸ hp : p ∈ u.readers))).1⟩
    · obtain ⟨reach,eq,agree⟩ := all event t later
      exact ⟨concatenate path.1 reach.1,eq.trans same,fun p hp => agree p (same.symm ▸ hp)⟩

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
