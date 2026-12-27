import ReplicaImage

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage ReplicaName ReplicaNamespace
open scoped Classical
noncomputable section
open ByteWrite (Events)
open ReplicaAdapter ReplicaPipeline
open Adaptive.TypedGraph
open ReplicationUnits (Data Edit Votes)

structure FileAttempt where
  linked : Bool
  loaded : Option ByteWrite.Bytes
  removed : Bool
  created : Bool
  events : Events
  synced : Bool

/-- Model of units::stage's emit branch, with extracted complete_loop.
    loaded describes a bounded read of the newly linked destination. -/
def emit (a : FileAttempt) (frame : Buffer) : Result (Option ByteWrite.Bytes) :=
  if a.linked && decide (a.loaded = some frame.val) then ok a.loaded
  else if (!a.linked || a.removed) && a.created then do
    let (done,_,out) ← writing.complete_loop ByteWrite.device (a.events,[]) frame
    ok (if done && a.synced then some out else none)
  else ok none

theorem emitSpec (a : FileAttempt) (frame : Buffer) (out : ByteWrite.Bytes)
    (h : emit a frame = ok (some out)) : out = frame.val := by
  obtain ⟨done,rest,bytes,run,post⟩ := ByteWrite.exactWrite a.events [] frame
  unfold emit at h
  split at h
  next link =>
    simp at link
    rw [link.2,Result.ok.injEq,Option.some.injEq] at h
    exact h.symm
  next =>
    split at h
    next =>
      rw [run,bind_ok] at h
      cases done <;> cases sync : a.synced <;> simp [sync] at h post
      exact h.symm.trans post
    next => simp at h

inductive Emitted (frame : Buffer) : List FileAttempt → List ReplicaVote.Item → Nat → Prop where
  | nil : Emitted frame [] [] 0
  | cons {as xs k} (a : FileAttempt) (out : ByteWrite.Bytes) (x : ReplicaVote.Item)
      (run : emit a frame = ok (some out)) (tail : Emitted frame as xs k) :
      Emitted frame (a::as) (x::xs) (k + if x.map (fun v => v.val) = some out then 0 else 1)

theorem emittedCount {frame as xs k} (h : Emitted frame as xs k) :
    xs.length = as.length ∧
    xs.length ≤ k + (xs.map value).count (some (raw frame.val)) := by
  induction h with
  | nil => simp
  | cons a out x run tail ih =>
    refine ⟨congrArg Nat.succ ih.1,?_⟩
    simp only [List.length_cons,List.map_cons,List.count_cons]
    split
    next same =>
      rw [emitSpec a _ _ run] at same
      have eq : value x = some (raw frame.val) := by
        simpa [value,Function.comp_def] using congrArg (Option.map raw) same
      rw [eq]
      simp only [beq_self_eq_true, ↓reduceIte]
      omega
    next => split <;> omega

theorem fromEmits {head : Word} {five : Bool} {crc : Checksum} {i : Nat}
    {r : Part} {e : Edit} {b frame : Buffer} {as : List FileAttempt} {k : Nat}
    (pos : r.index.val = i) (origin : replica.valid_origin r.origin head = ok true)
    (len : r.len.val = b.val.length) (sum : r.sum = crc (raw b.val)) (body : raw b.val = e.body)
    (built : ∃ a, replica.frame_tag r.origin r.index = ok a ∧
      frame.val = (Array.to_slice a).val ++ b.val)
    (configured : as.length = (width five).val)
    (trace : Emitted frame as r.slots.val k) (budget : 2*k < as.length) :
    SoundPart head five crc i r e b frame.len := by
  obtain ⟨a,enc,bytes⟩ := built
  obtain ⟨t,tagRun,tagBytes⟩ := tagSpec r.origin r.index
  rw [enc,Result.ok.injEq] at tagRun
  subst t
  have expected : raw frame.val = tag r.origin i ++ e.body := by
    rw [bytes,← pos,← tagBytes,← body]
    simp [raw]
  have size := congrArg List.length expected
  rw [← body] at size
  simp [raw,tagLength] at size
  obtain ⟨widthEq,count⟩ := emittedCount trace
  rw [expected] at count
  refine ⟨pos,origin,((frameSize _).2 _).mpr ?_,len,sum,body,widthEq.trans configured,by omega⟩
  change frame.val.length = r.len.val + 16
  omega

inductive Emissions (head : Word) (five : Bool) (crc : Checksum) :
    Nat → List Part → List Edit → Prop where
  | nil {i} : Emissions head five crc i [] []
  | cons {i rs es} {r : Part} {e : Edit} {b frame : Buffer} {as : List FileAttempt} {k : Nat}
      (pos : r.index.val = i) (origin : replica.valid_origin r.origin head = ok true)
      (len : r.len.val = b.val.length) (sum : r.sum = crc (raw b.val)) (body : raw b.val = e.body)
      (built : ∃ a, replica.frame_tag r.origin r.index = ok a ∧
        frame.val = (Array.to_slice a).val ++ b.val)
      (configured : as.length = (width five).val)
      (trace : Emitted frame as r.slots.val k) (budget : 2*k < as.length)
      (tail : Emissions head five crc (i+1) rs es) :
      Emissions head five crc i (r::rs) (e::es)

theorem emittedParts {head five crc i rs es} (h : Emissions head five crc i rs es) :
    Parts head five crc i rs es := by
  induction h with
  | nil => exact .nil
  | cons pos origin len sum body built configured trace budget _ ih =>
    exact .cons (fromEmits pos origin len sum body built configured trace budget) ih

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
