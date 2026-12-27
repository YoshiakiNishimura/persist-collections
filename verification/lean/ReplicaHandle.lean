import ReplicaSlotIO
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

/-- Namespace changes after open; writes may target any other object. -/
inductive WhileOpen (id : Nat) (start : Staging) : Staging → Prop where
  | opened : WhileOpen id start start
  | rebind {s} (prev : WhileOpen id start s) (path : Nat) (target : Option Target) :
      WhileOpen id start {s with names := Function.update s.names path target}
  | write {s} (prev : WhileOpen id start s) (k : Nat) (apart : k ≠ id) (v : Item) :
      WhileOpen id start {s with bytes := Function.update s.bytes k v}

theorem handleContent {id start final} (steps : WhileOpen id start final) :
    final.bytes id = start.bytes id := by
  induction steps with
  | opened => rfl
  | rebind _ _ _ ih => exact ih
  | write _ k apart v ih => simpa [Ne.symm apart] using ih

inductive HandleIO (expected : Size) : Item → Item → Prop where
  | unavailable : HandleIO expected none none
  | read {start final : Staging} {path obj out}
      (opened : start.names path = some obj)
      (steps : WhileOpen obj.id start final)
      (io : SlotIO expected (final.bytes obj.id) out) :
      HandleIO expected ((start.names path).bind fun t => start.bytes t.id) out

theorem handleSlot {expected file out} (h : HandleIO expected file out) :
    SlotIO expected file out := by
  cases h with
  | unavailable => exact .missing
  | read opened steps io =>
    rw [opened]
    rw [handleContent steps] at io
    exact io

theorem handleRows {expected files outputs}
    (h : List.Forall₂ (HandleIO expected) files outputs) :
    List.Forall₂ (SlotIO expected) files outputs := by
  induction h with
  | nil => exact .nil
  | cons io _ ih => exact .cons (handleSlot io) ih

theorem openedPublicSlot {fs : Inodes} {names : Children} {path obj final expected out}
    (opened : names path = some obj)
    (steps : WhileOpen obj.id ⟨names,fs.observed⟩ final)
    (io : SlotIO expected (final.bytes obj.id) out) :
    SlotIO expected ((names path).bind fun t => fs.observed t.id) out :=
  handleSlot (.read (start := ⟨names,fs.observed⟩) (path := path) opened steps io)

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
