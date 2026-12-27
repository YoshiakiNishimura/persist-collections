import ReplicaBootFailure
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

def bytesDone (xs : Chunks) := (xs.map (fun x => x.2.val)).sum

def PartialChunks (xs : Chunks) (b : Buffer) :=
  (∀ x ∈ xs, 0 < x.2.val) ∧ bytesDone xs < b.length

theorem retryLoop {b : Buffer} (h : b.length ≠ 0)
    (es : ByteWrite.Events) (prior : ByteWrite.Bytes) (n : Nat) :
    writing.complete_loop ByteWrite.device (List.replicate n .Interrupted ++ es,prior) b =
    writing.complete_loop ByteWrite.device (es,prior) b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    conv => lhs; unfold writing.complete_loop; rw [loop]
    simpa [List.replicate_succ,writing.complete_loop,writing.complete_loop.body,
      core.slice.Slice.is_empty,h,ByteWrite.device] using ih

theorem chunkStop {b : Buffer} {xs : Chunks} (cut : PartialChunks xs b)
    (n : Nat) (zero : Bool) (prior : ByteWrite.Bytes) (rest : ByteWrite.Events) :
    writing.complete_loop ByteWrite.device (chunkScript xs ++ (stopEvents n zero ++ rest),prior) b =
      ok (false,rest,prior ++ b.val.take (bytesDone xs)) := by
  induction xs generalizing b prior with
  | nil =>
    have h : b.length ≠ 0 := Nat.ne_of_gt cut.2
    simpa [chunkScript,bytesDone] using terminalStop b h n zero prior rest
  | cons x xs ih =>
    obtain ⟨r,k⟩ := x
    have pos : 0 < k.val := cut.1 (r,k) (by simp)
    have nz : k ≠ 0#usize := by scalar_tac
    have sum : bytesDone ((r,k)::xs) = k.val + bytesDone xs := by simp [bytesDone]
    have lt := cut.2
    rw [sum] at lt
    have h : b.length ≠ 0 := by omega
    have le : k.val ≤ b.length := by omega
    have big : ¬ b.val.length < k.val := Nat.not_lt.mpr le
    have tail : PartialChunks xs (b.drop k) := by
      refine ⟨fun y hy => cut.1 y (by simp [hy]),?_⟩
      change _ < (b.drop k).val.length
      rw [Slice.getElem!_val_drop,List.length_drop]
      have same : b.val.length = b.length := rfl
      omega
    have step := ih tail (prior ++ b.val.take k.val)
    rw [Slice.getElem!_val_drop,List.append_assoc,← List.take_add] at step
    rw [chunkScript,List.append_assoc,retryLoop h,sum]
    unfold writing.complete_loop
    rw [loop]
    simpa [writing.complete_loop,writing.complete_loop.body,core.slice.Slice.is_empty,h,
      ByteWrite.device,nz,big,core.slice.index.SliceIndexRangeFromUsizeSlice.index,le] using step

def StopsAt (pre body trailer : Buffer) (a : Attempt) (bytes : ByteWrite.Bytes) :=
  a.create = true ∧ completed a pre body trailer = false ∧ output a pre body trailer = bytes

def failEvents (xs : Chunks) (n : Nat) (zero : Bool) :=
  chunkScript xs ++ stopEvents n zero

theorem chunkHeader {pre : Buffer} (body trailer : Buffer) {xs : Chunks}
    (cut : PartialChunks xs pre) (n : Nat) (zero : Bool) :
    StopsAt pre body trailer ⟨true,true,failEvents xs n zero⟩ (pre.val.take (bytesDone xs)) := by
  obtain ⟨rest,run,_⟩ := completedSpec ⟨true,true,failEvents xs n zero⟩ pre body trailer
  have failed := chunkStop cut n zero [] []
  rw [List.append_nil,List.nil_append] at failed
  simp [failEvents,replica.stage_slot,slot,replica.write_slot,writing.complete,failed] at run
  exact ⟨rfl,run.1,run.2.2.symm⟩

theorem chunkBody {pre body : Buffer} (trailer : Buffer) {xs ys : Chunks}
    (hx : Covers xs pre) (cut : PartialChunks ys body) (n : Nat) (zero : Bool) :
    StopsAt pre body trailer ⟨true,true,chunkScript xs ++ failEvents ys n zero⟩
      (pre.val ++ body.val.take (bytesDone ys)) := by
  obtain ⟨rest,run,_⟩ := completedSpec ⟨true,true,chunkScript xs ++ failEvents ys n zero⟩ pre body trailer
  have first := chunkTransfer hx (failEvents ys n zero) []
  have failed := chunkStop cut n zero pre.val []
  rw [List.nil_append] at first
  unfold failEvents at first
  rw [List.append_nil] at failed
  simp [failEvents,replica.stage_slot,slot,replica.write_slot,writing.complete,first,failed] at run
  exact ⟨rfl,run.1,run.2.2.symm⟩

theorem chunkTrailer {pre body trailer : Buffer} {xs ys zs : Chunks}
    (hx : Covers xs pre) (hy : Covers ys body) (cut : PartialChunks zs trailer)
    (n : Nat) (zero : Bool) :
    StopsAt pre body trailer ⟨true,true,chunkScript xs ++ (chunkScript ys ++ failEvents zs n zero)⟩
      (pre.val ++ body.val ++ trailer.val.take (bytesDone zs)) := by
  obtain ⟨rest,run,_⟩ := completedSpec
    ⟨true,true,chunkScript xs ++ (chunkScript ys ++ failEvents zs n zero)⟩ pre body trailer
  have first := chunkTransfer hx (chunkScript ys ++ failEvents zs n zero) []
  have second := chunkTransfer hy (failEvents zs n zero) pre.val
  unfold failEvents at second
  have failed := chunkStop cut n zero (pre.val ++ body.val) []
  rw [List.nil_append] at first
  unfold failEvents at first
  rw [List.append_nil] at failed
  simp [failEvents,replica.stage_slot,slot,replica.write_slot,writing.complete,first,second,failed] at run
  exact ⟨rfl,run.1,by simpa [failEvents] using run.2.2.symm⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
