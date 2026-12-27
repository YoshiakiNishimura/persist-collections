import ReplicaLocalVote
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

-- An abandoned write may land repeatedly, with arbitrary bytes, at its original identity.
inductive LateWrites (start disk : DiskBytes) : DiskBytes → Prop where
  | quiet : LateWrites start disk disk
  | land {d k} (prior : LateWrites start disk d) (occupied : start k ≠ none)
      (bytes : ByteWrite.Bytes) : LateWrites start disk (Function.update d k (some bytes))

theorem lateFrame {start disk after} (late : LateWrites start disk after)
    {k : Nat} (free : start k = none) : after k = disk k := by
  induction late with
  | quiet => rfl
  | @land d j _ occupied bytes ih =>
    have different : k ≠ j := by rintro rfl; contradiction
    exact (Function.update_of_ne different _ _).trans ih

theorem failedWriteLands {start : DiskBytes} {k} (occupied : start k ≠ none) (disk : DiskBytes)
    (bytes : ByteWrite.Bytes) : LateWrites start disk (Function.update disk k (some bytes)) :=
  .land .quiet occupied bytes

theorem latePrefixVote {pre body a attempt base start five phase disk f}
    (kind : UnitKind) (named : raw pre.val = ReplicaName.name (firstGen five kind))
    (enc : replica.seal_trailer pairAdapter f pre body = ok a)
    (run : FirstPrefix pre body (Array.to_slice a) attempt base start five phase disk)
    (pending : Bool) (tails : List String) {es : List RawEntry}
    (order : es.Perm (baseline ((firstNamespace (firstGen five kind) disk pending phase).map Prod.fst) tails))
    (fs : Inodes) (fault : Nat → ReplicaSize.Row)
    {after : DiskBytes} (late : LateWrites start disk after)
    (stable : prefixVisible pending phase = true → ∀ i, i < (width five).val → base+i ∉ fs.bad →
      (fs.stored (base+i)).map (fun v => v.val) = after (base+i))
    (budget : prefixVisible pending phase = true → 2 * localFaults fs base five < (width five).val) :
    let seen := prefixVisible pending phase
    createPermitted es = ok (!seen) ∧
    replica.try_newest decimalProducer ⟨es,none,∅⟩ =
      ok (.Ok (if seen then some (firstGen five kind) else none)) ∧
    (seen = true → EnvelopeRead five (manifestRows fs base five fault) f pre body) := by
  refine localPrefixVote kind named enc run pending tails order fs fault ?_ budget
  intro seen i hi healthy
  have free := (sequenceFresh (visibleSequence run seen)).1 i hi
  exact (stable seen i hi healthy).trans (lateFrame late free)

inductive AttemptsFrom (initial : DiskBytes) : DiskBytes → Prop where
  | start : AttemptsFrom initial initial
  | slot {disk final pre body trailer a k done}
      (prior : AttemptsFrom initial disk)
      (step : slotAction pre body trailer a k disk = ok (done,final)) :
      AttemptsFrom initial final
  | delayed {disk after} (prior : AttemptsFrom initial disk)
      (late : LateWrites disk disk after) : AttemptsFrom initial after

theorem occupiedPersists {initial disk} (attempts : AttemptsFrom initial disk) {k}
    (used : initial k ≠ none) : disk k ≠ none := by
  induction attempts with
  | start => exact used
  | @slot before final pre body trailer a j done prior step ih =>
    rw [runAction] at step
    split at step
    next free =>
      have ne : k ≠ j := by rintro rfl; contradiction
      rw [Result.ok.injEq,Prod.mk.injEq] at step
      rw [← step.2,nextDisk]
      split <;> simpa [ne] using ih
    next =>
      rw [Result.ok.injEq,Prod.mk.injEq] at step
      rwa [← step.2]
  | delayed prior late ih =>
    induction late with
    | quiet => exact ih
    | @land d j _ _ bytes prev =>
      by_cases eq : k = j
      · simp [eq]
      · simpa [Function.update_of_ne eq] using prev

theorem liftDelayed {initial start disk after}
    (attempts : AttemptsFrom initial start) (late : LateWrites initial disk after) :
    LateWrites start disk after := by
  induction late with
  | quiet => exact .quiet
  | land _ used bytes ih => exact .land ih (occupiedPersists attempts used) bytes

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
