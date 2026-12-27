import ReplicaAllEffects
namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage
open Adaptive.TypedGraph
open ReplicationUnits (Edit Data literal header)
open Planner.Folding (source)
open scoped Classical
noncomputable section
open ReplicaAdapter ReplicaPipeline ReplicaName ReplicaNamespace

/-- Successful reads from the beginning of a stable regular file. -/
inductive ReadChunks : Nat → ByteWrite.Bytes → ByteWrite.Bytes → Prop where
  | eof {n} : ReadChunks n [] []
  | limit {xs} : ReadChunks 0 xs []
  | read {n xs ys} (chunk : ByteWrite.Bytes) (positive : 0 < chunk.length)
      (tail : ReadChunks n xs ys) :
      ReadChunks (chunk.length+n) (chunk ++ xs) (chunk ++ ys)

theorem belowLimit {n xs ys} (read : ReadChunks n xs ys) (short : ys.length < n) :
    ys = xs := by
  induction read with
  | eof => rfl
  | limit => omega
  | read chunk _ _ ih =>
    rw [List.length_append] at short
    rw [ih (by omega)]

def boundedLoad (file : Item) (expected : Size) (loaded : Option ByteWrite.Bytes) : Prop :=
  loaded = none ∨ ∃ (v : alloc.vec.Vec Std.U8) (actual : Size) (out : ByteWrite.Bytes),
    file = some v ∧ expected.val ≤ vecLimit ∧
    ReadChunks (expected.val + 1) v.val out ∧ actual.val = out.length ∧
    loaded = (if replica.final_len actual expected = ok true then some out else none)

theorem loadComplete {file expected loaded} (read : boundedLoad file expected loaded)
    (hit : loaded ≠ none) :
    file.map (fun v => v.val) = loaded ∧ expected.val+1 < 2^64 := by
  obtain absent | ⟨v,actual,out,eq,small,chunks,size,result⟩ := read
  · contradiction
  split at result
  next accepted =>
    rw [finalLen] at accepted
    have complete := belowLimit chunks (by omega)
    refine ⟨by rw [eq,result,complete]; rfl,?_⟩
    unfold vecLimit at small
    have cap : Usize.max < 2^64 := by
      rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max,U64.max,U32.numBits,U64.numBits]
    omega
  next => contradiction

def FileIO (fs : Inodes) {five} (a : Allocation five) (trace : Nat → FileAttempt)
    (frame : Buffer) : Prop :=
  ∀ i, i < (width five).val →
    let t := trace i
    (t.linked = true → boundedLoad (fs.stored (a.old i)) frame.len t.loaded) ∧
    (reuseLink t frame ≠ true → t.created = true → t.synced = true →
      ∀ rest out, writing.complete_loop ByteWrite.device (t.events,[]) frame = ok (true,rest,out) →
      (fs.stored (a.first+i)).map (fun v => v.val) = some out)

theorem readEffects {fs five trace frame} {a : Allocation five}
    (io : FileIO fs a trace frame) : FileEffects fs a trace frame := by
  intro i hi
  refine ⟨fun linked hit => ?_,(io i hi).2⟩
  exact (loadComplete ((io i hi).1 linked) (by rw [hit]; simp)).1

theorem loadedPlacement {fs five trace frame} (a : Allocation five)
    (run : replica.emit_slots (unitSink trace frame) () five = ok (.Ok (),()))
    (io : FileIO fs a trace frame) :
    LinkHistory five (a.names trace frame) ∧
    Placed fs trace frame 0 ((List.range (width five).val).map (a.names trace frame)) :=
  placeSlots a run (readEffects io)

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
