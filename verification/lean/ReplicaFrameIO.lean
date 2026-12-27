import ReplicaPinnedDir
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

def FrameAt (descs : List Descriptor) (j : Nat) (size : Size) :=
  ∃ (e : Descriptor) (len : Size), descs[j]? = some e ∧ len.val = e.length ∧
    replica.frame_len len = ok (some size) ∧ size.val = e.length + 16

theorem stagedSizes {live : Nat → Prop} {d : Storage} {b : Blocks live d.five}
    {fresh p old n xs start final}
    (steps : PartSteps b.toPartPaths d fresh p old n xs start final) :
    let ds := List.zipWith (describe d.crc) (originsAt fresh p old n xs) (xs.map toEdit)
    ds.length = xs.length ∧ ∀ j, j < xs.length → ∃ size, FrameAt ds j size := by
  induction steps with
  | nil => simp [originsAt]
  | @cons n x xs s t u hn hx one rest ih =>
    dsimp only at ih ⊢
    simp only [originsAt,List.map_cons,List.zipWith_cons_cons,List.length_cons]
    refine ⟨congrArg Nat.succ ih.1,?_⟩
    intro j hj
    cases j with
    | succ j => simpa [FrameAt] using ih.2 j (by omega)
    | zero =>
      let len := (asBlock (toEdit x).body hx).len
      let size := (partFrame fresh p old n x hn hx).len
      have l : len.val = (toEdit x).body.length := by simp [len,asBlock]
      have sz : size.val = (toEdit x).body.length + 16 := by
        simp [size,partFrame,asFrame,buildFrame,frameBytes,asBlock,Nat.add_comm]
      exact ⟨size,_,len,rfl,l,(frameSize len).2 size |>.mpr (by omega),sz⟩

theorem frameIOCTL {c q w last}
    (h : History c q (w,MigrationCTL.Phase.pinned,running) last)
    {diff s} {before names n} {x next : Gen} {removed pending ys} {d : Storage} {live : Nat → Prop} {b : Blocks live d.five}
    {p old initial parts} {xs : List DiskEdit} {fs : Inodes}
    (items : xs.map toEdit = entries s)
    (steps : PartSteps b.toPartPaths d x.1 p old 0 xs (beginStage initial) parts)
    (initialReads : InitialReads (d := d) b initial x.1 p old 0 xs)
    (prior : Live n names) (listed : ListsTree before names)
    (fresh : x.1.val = n+1)
    (order : (cut names x n .cleanup true removed).Perm ys)
    (observe : ∀ y, replica.newest source ys = ok (some y) →
      ∀ j, j < xs.length → ∀ size,
        FrameAt (fullPlan d.crc s (originsAt x.1 p old 0 xs)).parts j size →
        List.Forall₂ (SlotIO size)
        (publicSlots d fs b (pinnedTree before x next n parts removed pending) y j) (d.observed j).val)
    (budget : 2 * fs.bad.length < (width d.five).val)
    (writer : Writer diff x.1 s (originsAt x.1 p old 0 xs))
    (f : PairDigest) (pre body : Buffer) (attempt : Nat → Attempt)
    (other : replica.Barrier → Bool) (result : replica.Outcome)
    (accepted : result ≠ .Rejected)
    (inner : Payload → Option Manifest)
    (checked : inner (raw body.val) = some (fullPlan d.crc s (originsAt x.1 p old 0 xs)))
    (limit : Size) (readerLimit : limit.val = vecLimit)
    (original synced : DiskBytes) (disk : asItems original = parts.bytes)
    (published : ∀ a, replica.seal_trailer pairAdapter f pre body = ok a →
      replica.publish (diskPublisher pre body (Array.to_slice a) attempt (b.floor + 5*xs.length)
        (checkedStage pre.len body.len limit other)) original d.five = ok (result,synced))
    {staging nextPre nextBody nextTrailer nextAttempt nextBase nextOther start final}
    (trace : StagingTrace (fun k => k < b.floor + 5*xs.length + (width d.five).val)
      (beginStage (asItems synced)) staging)
    (startFiles : asItems start = staging.bytes)
    (rejected : replica.publish
      (diskPublisher nextPre nextBody nextTrailer nextAttempt nextBase nextOther)
      start d.five = ok (.Rejected,final))
    (stored : fs.stored = asItems final)
    (folder : Folder)
    (reads : ∀ i, i < (width d.five).val → b.floor + 5*xs.length+i ∉ fs.bad →
      ∃ (n : Word) (file bytes : alloc.vec.Vec Std.U8),
        fs.observed (b.floor + 5*xs.length+i) = some file ∧ (folder.manifest i).1 = some n ∧
        n.val = file.val.length ∧ ReadChunks (n.val+1) file.val bytes.val ∧
        (folder.manifest i).2 = some bytes)
    (attrs : Side → Data) (decode : Data → Option Replication.Bundle)
    (codec : decode (raw s.current.val) = some (Replication.bundle w x.1.val attrs .source)) :
    let v := MigrationCTL.version w .source
    replica.newest source ys = ok (some x) ∧
    (∃ (g : Replication.Group Manifest (fullPlan d.crc s (originsAt x.1 p old 0 xs))) (vote : Concrete g),
      vote.five = d.five ∧ readFull vote x.1 diff d = ok (some (raw s.current.val)) ∧
      decoded decode x.1.val v.number (some (raw s.current.val)) = some (attrs .source,v)) ∧
    v.value.Valid ∧ Above v last ∧
    AG engine (w,MigrationCTL.Phase.pinned,recovered .source) (guarantee engine last) := by
  have sizes : ∀ j, j < xs.length → ∃ size,
      FrameAt (fullPlan d.crc s (originsAt x.1 p old 0 xs)).parts j size := by
    unfold fullPlan
    rw [← items]
    exact (stagedSizes steps).2
  let expected := fun j => if hj : j < xs.length then (sizes j hj).choose else 0#usize
  refine slotIOCTL h items steps initialReads prior listed fresh order expected
    (next := next) (pending := pending) ?_ budget writer f pre body attempt other result
    accepted inner checked limit readerLimit original synced disk published trace startFiles
    rejected stored folder reads attrs decode codec
  intro y run j hj
  apply observe y run j hj
  simpa [expected,hj] using (sizes j hj).choose_spec

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
