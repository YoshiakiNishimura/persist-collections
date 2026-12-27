import ReplicaBootRun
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

def fullEvents (b : Buffer) : ByteWrite.Events :=
  if b.length = 0 then [] else [.Written b.len]

def Transfers (b : Buffer) (events : ByteWrite.Events) : Prop :=
  ∀ rest prior, writing.complete_loop ByteWrite.device (events ++ rest,prior) b =
    ok (true,rest,prior ++ b.val)

theorem emptyTransfer (b : Buffer) (h : b.length = 0) : Transfers b [] := by
  intro rest prior
  unfold writing.complete_loop
  rw [loop]
  simp [writing.complete_loop.body,core.slice.Slice.is_empty,List.length_eq_zero_iff.mp h]

theorem progressTransfer {b : Buffer} {n : Std.Usize} {es}
    (pos : n ≠ 0#usize) (le : n.val ≤ b.length)
    (tail : Transfers (b.drop n) es) : Transfers b (.Written n :: es) := by
  intro rest prior
  have h : b.length ≠ 0 := by scalar_tac
  have big : ¬ b.val.length < n.val := Nat.not_lt.mpr le
  have step := tail rest (prior ++ b.val.take n.val)
  rw [Slice.getElem!_val_drop,List.append_assoc,List.take_append_drop] at step
  unfold writing.complete_loop
  rw [loop]
  simpa [writing.complete_loop,writing.complete_loop.body,core.slice.Slice.is_empty,h,
    ByteWrite.device,pos,big,core.slice.index.SliceIndexRangeFromUsizeSlice.index,le] using step

theorem fullTransfer (b : Buffer) : Transfers b (fullEvents b) := by
  unfold fullEvents
  split
  · exact emptyTransfer b (by assumption)
  · apply progressTransfer
    · scalar_tac
    · simp
    · apply emptyTransfer
      simp [Slice.getElem!_val_drop]

def transferAttempt (events : Buffer → ByteWrite.Events) (pre body trailer : Buffer) : Attempt :=
  ⟨true,true,events pre ++ (events body ++ events trailer)⟩

theorem transferCompleted (events : Buffer → ByteWrite.Events)
    (works : ∀ b, Transfers b (events b)) (pre body trailer : Buffer) :
    completed (transferAttempt events pre body trailer) pre body trailer = true := by
  obtain ⟨rest,run,_⟩ := completedSpec (transferAttempt events pre body trailer) pre body trailer
  have first := works pre (events body ++ events trailer) []
  have second := works body (events trailer) pre.val
  have third := works trailer [] (pre.val ++ body.val)
  rw [List.nil_append] at first
  rw [List.append_nil] at third
  simp [transferAttempt,replica.stage_slot,slot,replica.write_slot,writing.complete,
    first,second,third] at run
  exact run.1
theorem eventRecovery {pre body f a} (events : Buffer → ByteWrite.Events) (works : ∀ b, Transfers b (events b))
    (base : Nat) (five synced : Bool) (limit : Std.Usize)
    (kind : UnitKind) (named : raw pre.val = ReplicaName.name (firstGen five kind))
    (enc : replica.seal_trailer pairAdapter f pre body = ok a)
    (fit : replica.fits_envelope pre.len body.len limit = ok true)
    (junk : Nat → Item) (fault : Nat → ReplicaSize.Row) (tails : List String) :
    ∃ disk, replica.publish (diskPublisher pre body (Array.to_slice a) (fun _ => transferAttempt events pre body (Array.to_slice a)) base
      (checkedStage pre.len body.len limit (bootBarriers synced))) freshStage five =
      ok (bootResult synced,disk) ∧
      EnvelopeRead five (bootRows disk base five junk fault) f pre body ∧
      (synced = false → ∀ n,
        let event := fun names => BootEvent.mk .Uncertain names (firstGen five kind)
          (EnvelopeRead five (bootRows disk base five junk fault) f pre body)
        RescannedChain (List.replicate n (event (baseline [] tails)))
          (event (baseline [firstGen five kind] tails))) := by
  exact scriptedRecovery (fun _ => transferAttempt events pre body (Array.to_slice a))
    base five synced limit kind named enc fit (fun _ _ => transferCompleted events works _ _ _)
    junk fault tails

theorem fullEventRecovery {pre body f a}
    (base : Nat) (five synced : Bool) (limit : Std.Usize)
    (kind : UnitKind) (named : raw pre.val = ReplicaName.name (firstGen five kind))
    (enc : replica.seal_trailer pairAdapter f pre body = ok a)
    (fit : replica.fits_envelope pre.len body.len limit = ok true)
    (junk : Nat → Item) (fault : Nat → ReplicaSize.Row) (tails : List String) :
    ∃ disk, replica.publish (diskPublisher pre body (Array.to_slice a) (fun _ => transferAttempt fullEvents pre body (Array.to_slice a)) base
      (checkedStage pre.len body.len limit (bootBarriers synced))) freshStage five =
      ok (bootResult synced,disk) ∧
      EnvelopeRead five (bootRows disk base five junk fault) f pre body ∧
      (synced = false → ∀ n,
        let event := fun names => BootEvent.mk .Uncertain names (firstGen five kind)
          (EnvelopeRead five (bootRows disk base five junk fault) f pre body)
        RescannedChain (List.replicate n (event (baseline [] tails)))
          (event (baseline [firstGen five kind] tails))) := by
  exact eventRecovery fullEvents fullTransfer base five synced limit kind named enc fit junk fault tails

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
