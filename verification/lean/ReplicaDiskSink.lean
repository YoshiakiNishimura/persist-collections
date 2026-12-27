import ReplicaCapacity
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

abbrev DiskBytes := Nat → Option ByteWrite.Bytes
abbrev DiskState := ByteWrite.Events × DiskBytes

def diskSink (k : Nat) : writing.Sink DiskState where
  attempt s b := match s.1 with
    | [] => ok (.Error,s)
    | .Written n :: es =>
      let bytes := (s.2 k).getD []
      ok (.Written n,es,Function.update s.2 k (some (bytes ++ b.val.take n.val)))
    | e :: es => ok (e,es,s.2)

def openDisk (disk : DiskBytes) (k : Nat) (events : ByteWrite.Events)
    (bytes : ByteWrite.Bytes) : DiskState :=
  (events,Function.update disk k (some bytes))

theorem diskLoop (disk : DiskBytes) (k : Nat) (events : ByteWrite.Events)
    (bytes : ByteWrite.Bytes) (b : Buffer) :
    ∃ done rest out,
      writing.complete_loop ByteWrite.device (events,bytes) b = ok (done,rest,out) ∧
      writing.complete_loop (diskSink k) (openDisk disk k events bytes) b =
        ok (done,openDisk disk k rest out) := by
  induction events generalizing bytes b with
  | nil =>
    unfold writing.complete_loop
    rw [loop,loop]
    by_cases h : b.length = 0 <;>
      simp [writing.complete_loop.body,core.slice.Slice.is_empty,h,ByteWrite.device,diskSink,openDisk]
  | cons e es ih =>
    unfold writing.complete_loop
    rw [loop,loop]
    by_cases h : b.length = 0
    · simp [writing.complete_loop.body,core.slice.Slice.is_empty,h,openDisk]
    cases e with
    | Error => simp [writing.complete_loop.body,core.slice.Slice.is_empty,h,ByteWrite.device,diskSink,openDisk]
    | Interrupted =>
      simpa [writing.complete_loop,writing.complete_loop.body,core.slice.Slice.is_empty,h,
        ByteWrite.device,diskSink,openDisk] using ih bytes b
    | Written n =>
      by_cases z : n = 0#usize
      · subst n
        simp [writing.complete_loop.body,core.slice.Slice.is_empty,h,ByteWrite.device,diskSink,openDisk]
      by_cases big : b.val.length < n.val
      · simp [writing.complete_loop.body,core.slice.Slice.is_empty,h,ByteWrite.device,diskSink,
          openDisk,z,big]
      have le : n.val ≤ b.length := Nat.le_of_not_lt big
      simpa [writing.complete_loop,writing.complete_loop.body,core.slice.Slice.is_empty,h,
        ByteWrite.device,diskSink,openDisk,z,big,core.slice.index.SliceIndexRangeFromUsizeSlice.index,le]
        using ih (bytes ++ b.val.take n.val) (b.drop n)

def diskSlot (k : Nat) (create sync : Bool) : replica.PrivateSlot DiskState where
  SlotFileInst := ⟨diskSink k, fun s => ok (sync,s)⟩
  create s := if create && (s.2 k).isNone then ok (true,openDisk s.2 k s.1 [])
    else ok (false,s)

theorem diskStage (disk : DiskBytes) (k : Nat) (fresh : disk k = none)
    (a : Attempt) (pre body trailer : Buffer) :
    ∃ rest, replica.stage_slot (diskSlot k a.create a.sync) (a.events,disk) pre body trailer =
      ok (completed a pre body trailer,rest,
        if a.create then Function.update disk k (some (output a pre body trailer)) else disk) := by
  obtain ⟨rest,exec,_⟩ := completedSpec a pre body trailer
  refine ⟨rest,?_⟩
  cases create : a.create with
  | false =>
    simp [replica.stage_slot,slot,create] at exec
    simp [replica.stage_slot,diskSlot,exec.1,exec.2.1]
  | true =>
    obtain ⟨x,e1,b1,h1,d1⟩ := diskLoop disk k a.events [] pre
    obtain ⟨y,e2,b2,h2,d2⟩ := diskLoop disk k e1 b1 body
    obtain ⟨z,e3,b3,h3,d3⟩ := diskLoop disk k e2 b2 trailer
    unfold openDisk at d1 d2 d3
    cases x <;> cases y <;> cases z <;>
      simp [replica.stage_slot,slot,create,replica.write_slot,writing.complete,h1,h2,h3] at exec <;>
      simp [replica.stage_slot,diskSlot,fresh,replica.write_slot,writing.complete,d1,d2,d3,
        exec.1,← exec.2.1,← exec.2.2,openDisk]

theorem diskCollision {disk : DiskBytes} {k : Nat} (occupied : disk k ≠ none)
    (a : Attempt) (pre body trailer : Buffer) :
    replica.stage_slot (diskSlot k a.create a.sync) (a.events,disk) pre body trailer =
      ok (false,a.events,disk) := by
  obtain ⟨bytes,eq⟩ := Option.ne_none_iff_exists'.mp occupied
  simp [replica.stage_slot,diskSlot,eq]

theorem diskFrame {disk : DiskBytes} {k : Nat} {a : Attempt} {pre body trailer : Buffer}
    {done rest final}
    (run : replica.stage_slot (diskSlot k a.create a.sync) (a.events,disk) pre body trailer =
      ok (done,rest,final)) :
    (∀ j, j ≠ k → final j = disk j) ∧
    (done = true → disk k = none ∧ a.create = true ∧ a.sync = true ∧
      final k = some (output a pre body trailer)) := by
  by_cases free : disk k = none
  · obtain ⟨_,eq⟩ := diskStage disk k free a pre body trailer
    rw [run,Result.ok.injEq,Prod.mk.injEq,Prod.mk.injEq] at eq
    rw [eq.1,eq.2.2]
    constructor
    · intro j ne
      split <;> simp [ne]
    · intro success
      obtain ⟨_,_,ok⟩ := completedSpec a pre body trailer
      obtain ⟨created,synced⟩ := ok success
      simp [free,created,synced]
  · rw [diskCollision free,Result.ok.injEq,Prod.mk.injEq,Prod.mk.injEq] at run
    simp [← run.1,← run.2.2]

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
