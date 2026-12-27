import ReplicaFirstBarrier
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

theorem sequenceWire {pre body a attempt base start n disk f}
    (enc : replica.seal_trailer pairAdapter f pre body = ok a)
    (seq : DiskSequence pre body (Array.to_slice a) attempt base start n disk) :
    ∀ i, i < n → (disk (base+i)).map raw = some (wire f (raw pre.val) (raw body.val)) := by
  induction seq with
  | empty => simp
  | @write n disk final prior step ih =>
    have done := actionSuccess step
    obtain ⟨rest,exec,flags⟩ := completedSpec (attempt n) pre body (Array.to_slice a)
    obtain ⟨created,synced⟩ := flags done
    rw [runAction] at step
    split at step
    · rw [Result.ok.injEq,Prod.mk.injEq] at step
      rw [← step.2,nextDisk,ite_eq_left created]
      intro i hi
      by_cases last : i = n
      · subst i
        rw [Function.update_self,Option.map_some]
        rw [created,synced,done] at exec
        exact congrArg some (stagedWire ⟨a,(attempt n).events,rest,enc,exec⟩)
      · rw [Function.update_of_ne (by omega)]
        exact ih i (by omega)
    · simp at step

inductive FirstPhase where
  | writing | staged | renamed | synced

-- The torn case is terminal. Only completed, synchronised slots can reach rename.
inductive FirstPrefix (pre body trailer : Buffer) (attempt : Nat → Attempt)
    (base : Nat) (start : DiskBytes) (five : Bool) : FirstPhase → DiskBytes → Prop where
  | partialSlot {n disk} (seq : DiskSequence pre body trailer attempt base start n disk)
      (lt : n < (width five).val) (partialBytes : Option ByteWrite.Bytes) :
      FirstPrefix pre body trailer attempt base start five .writing
        (Function.update disk (base+n) partialBytes)
  | staged {disk} (seq : DiskSequence pre body trailer attempt base start (width five).val disk) :
      FirstPrefix pre body trailer attempt base start five .staged disk
  | rename {disk} (ready : FirstPrefix pre body trailer attempt base start five .staged disk) :
      FirstPrefix pre body trailer attempt base start five .renamed disk
  | sync {disk} (moved : FirstPrefix pre body trailer attempt base start five .renamed disk) :
      FirstPrefix pre body trailer attempt base start five .synced disk

def prefixVisible (pending : Bool) : FirstPhase → Bool
  | .writing | .staged => false
  | .renamed => pending
  | .synced => true

theorem visibleSequence {pre body trailer attempt base start five phase disk pending}
    (run : FirstPrefix pre body trailer attempt base start five phase disk)
    (seen : prefixVisible pending phase = true) :
    DiskSequence pre body trailer attempt base start (width five).val disk := by
  induction run with
  | partialSlot => contradiction
  | staged seq => exact seq
  | rename ready _ => cases ready with | staged seq => exact seq
  | sync moved _ => cases moved with | rename ready => cases ready with | staged seq => exact seq


-- Empty public namespace initially. The same binding carries both the name and slot image.
def firstNamespace (x : Gen) (disk : DiskBytes) (pending : Bool) :
    FirstPhase → List (Gen × DiskBytes)
  | .writing | .staged => []
  | .renamed => if pending then [(x,disk)] else []
  | .synced => [(x,disk)]

theorem prefixRestart {pre body a attempt base start five phase disk f}
    (kind : UnitKind) (named : raw pre.val = ReplicaName.name (firstGen five kind))
    (enc : replica.seal_trailer pairAdapter f pre body = ok a)
    (run : FirstPrefix pre body (Array.to_slice a) attempt base start five phase disk)
    (pending : Bool) (tails : List String) {es : List RawEntry}
    (order : es.Perm (baseline ((firstNamespace (firstGen five kind) disk pending phase).map Prod.fst) tails)) :
    let visible := prefixVisible pending phase
    createPermitted es = ok (!visible) ∧
    replica.try_newest decimalProducer ⟨es,none,∅⟩ =
      ok (.Ok (if visible then some (firstGen five kind) else none)) ∧
    ∀ entry ∈ firstNamespace (firstGen five kind) disk pending phase,
      entry.1 = firstGen five kind ∧ ∀ i, i < (width five).val →
        (entry.2 (base+i)).map raw = some (wire f (ReplicaName.name entry.1) (raw body.val)) := by
  have shape : firstNamespace (firstGen five kind) disk pending phase =
      if prefixVisible pending phase then [(firstGen five kind,disk)] else [] := by
    cases phase <;> cases pending <;> rfl
  have listing : es.Perm (firstListing five kind (prefixVisible pending phase) tails) := by
    rw [shape] at order
    unfold firstListing
    split <;> simp_all
  refine ⟨firstRetry _ _ _ _ listing,firstScan _ _ _ _ listing,?_⟩
  rw [shape]
  split
  next seen =>
    intro entry mem
    rw [List.mem_singleton] at mem
    subst entry
    exact ⟨rfl,by simpa only [named] using sequenceWire enc (visibleSequence run seen)⟩
  next => simp

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
