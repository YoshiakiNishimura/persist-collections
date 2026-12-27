import ReplicaBootPartitions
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

def stopEvents (n : Nat) (zero : Bool) : ByteWrite.Events :=
  List.replicate n .Interrupted ++ [if zero then .Written 0#usize else .Error]

theorem terminalStop (b : Buffer) (h : b.length ≠ 0) (n : Nat) (zero : Bool)
    (prior : ByteWrite.Bytes) (rest : ByteWrite.Events) :
    writing.complete_loop ByteWrite.device (stopEvents n zero ++ rest,prior) b =
      ok (false,rest,prior) := by
  induction n with
  | zero =>
    unfold writing.complete_loop
    rw [loop]
    cases zero <;> simp [stopEvents,writing.complete_loop.body,core.slice.Slice.is_empty,h,
      ByteWrite.device]
  | succ n ih =>
    unfold writing.complete_loop
    rw [loop]
    simpa [stopEvents,List.replicate_succ,writing.complete_loop,writing.complete_loop.body,
      core.slice.Slice.is_empty,h,ByteWrite.device] using ih

def cutEvents (k : Std.Usize) (n : Nat) (zero : Bool) : ByteWrite.Events :=
  if k = 0#usize then stopEvents n zero else .Written k :: stopEvents n zero

theorem partialStop (b : Buffer) (k : Std.Usize) (lt : k.val < b.length)
    (n : Nat) (zero : Bool) (prior : ByteWrite.Bytes) (rest : ByteWrite.Events) :
    writing.complete_loop ByteWrite.device (cutEvents k n zero ++ rest,prior) b =
      ok (false,rest,prior ++ b.val.take k.val) := by
  have h : b.length ≠ 0 := by omega
  by_cases empty : k = 0#usize
  · subst k
    simpa [cutEvents] using terminalStop b h n zero prior rest
  have big : ¬ b.val.length < k.val := Nat.not_lt.mpr lt.le
  have remaining : (b.drop k).length ≠ 0 := by
    change (b.drop k).val.length ≠ 0
    rw [Slice.getElem!_val_drop,List.length_drop]
    exact Nat.sub_ne_zero_of_lt lt
  unfold writing.complete_loop
  rw [loop]
  simpa [cutEvents,empty,writing.complete_loop,writing.complete_loop.body,core.slice.Slice.is_empty,
    h,ByteWrite.device,big,core.slice.index.SliceIndexRangeFromUsizeSlice.index,lt.le]
    using terminalStop (b.drop k) remaining n zero (prior ++ b.val.take k.val) rest

def failedBody (pre : Buffer) (k : Std.Usize) (n : Nat) (zero : Bool) : Attempt :=
  ⟨true,true,fullEvents pre ++ cutEvents k n zero⟩

theorem failedBodyResult (pre body trailer : Buffer) (k : Std.Usize) (lt : k.val < body.length)
    (n : Nat) (zero : Bool) :
    let a := failedBody pre k n zero
    completed a pre body trailer = false ∧ output a pre body trailer =
      pre.val ++ body.val.take k.val := by
  obtain ⟨rest,run,_⟩ := completedSpec (failedBody pre k n zero) pre body trailer
  have first := fullTransfer pre (cutEvents k n zero) []
  have second := partialStop body k lt n zero pre.val []
  rw [List.nil_append] at first
  rw [List.append_nil] at second
  simp [failedBody,replica.stage_slot,slot,replica.write_slot,writing.complete,first,second] at run
  exact ⟨run.1,run.2.2.symm⟩

theorem failedBodyRun (pre body trailer : Buffer) (k : Std.Usize) (lt : k.val < body.length)
    (n : Nat) (zero five : Bool) (base : Nat) :
    replica.publish (diskPublisher pre body trailer (fun _ => failedBody pre k n zero)
      base (bootBarriers true)) freshStage five =
      ok (.Rejected,Function.update freshStage base (some (pre.val ++ body.val.take k.val))) := by
  obtain ⟨failed,bytes⟩ := failedBodyResult pre body trailer k lt n zero
  have step : slotAction pre body trailer (failedBody pre k n zero) base freshStage =
      ok (false,Function.update freshStage base (some (pre.val ++ body.val.take k.val))) := by
    rw [runAction,ite_eq_left (by rfl),failed,nextDisk,ite_eq_left (by rfl),bytes]
  simp [replica.publish,diskPublisher,bootBarriers,step]

theorem failedBodyEpoch (pre body trailer : Buffer) (k : Std.Usize) (lt : k.val < body.length)
    (n : Nat) (zero five : Bool) (base : Nat) (kind : UnitKind) (tails : List String) :
    BootEpoch ⟨.Rejected,baseline [] tails,firstGen five kind,False⟩ := by
  refine .rejected (failedBodyRun pre body trailer k lt n zero five base) kind tails ?_
  intro good saved pub
  cases five <;> simp [replica.publish,jointRecorder,bootBarriers] at pub
  all_goals split_ifs at pub <;> simp at pub <;> subst saved <;>
    exact ⟨[],fun _ => none,by intro j; cases j <;> simp [jointHistory],by simp [firstListing]⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
