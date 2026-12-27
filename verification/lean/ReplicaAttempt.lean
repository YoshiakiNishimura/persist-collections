import ReplicaPrivate
namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage
open Adaptive.TypedGraph
open ReplicationUnits (Edit Data literal header)
open Planner.Folding (source)
open scoped Classical
noncomputable section
open ReplicaAdapter ReplicaPipeline ReplicaName ReplicaNamespace

def attach (s : Staging) (path old : Nat) (a : FileAttempt) : Staging :=
  if a.linked then {s with names := Function.update s.names path (some (.linked old))}
  else s

def unbind (s : Staging) (path : Nat) (a : FileAttempt) : Staging :=
  if a.linked && a.removed then {s with names := Function.update s.names path none}
  else s

def storePrefix (s : Staging) (path fresh : Nat) (out : ByteWrite.Bytes)
    (small : out.length ≤ Usize.max) : Staging :=
  ⟨Function.update s.names path (some (.created fresh)),
   Function.update s.bytes fresh (some (alloc.vec.Vec.from out small))⟩

def AttemptEffect (s : Staging) (path old fresh : Nat) (a : FileAttempt)
    (frame : Buffer) (t : Staging) (result : Option ByteWrite.Bytes) : Prop :=
  let linked := attach s path old a
  let ready := unbind linked path a
  if reuseLink a frame then t = linked ∧ result = a.loaded
  else if (!a.linked || a.removed) && a.created then
    ∃ (done : Bool) (rest : ByteWrite.Events) (out : ByteWrite.Bytes) (small : out.length ≤ Usize.max),
      writing.complete_loop ByteWrite.device (a.events,[]) frame = ok (done,rest,out) ∧
      (∃ tail, out ++ tail = frame.val) ∧
      t = storePrefix ready path fresh out small ∧
      result = (if done && a.synced then some out else none)
  else t = ready ∧ result = none

theorem privateAttempt {live initial s} (before : PrivateRun live initial s)
    (path old fresh : Nat) (a : FileAttempt) (frame : Buffer)
    (empty : s.names path = none)
    (exclusive : reuseLink a frame ≠ true → ((!a.linked || a.removed) && a.created) = true →
      ¬ live fresh) :
    ∃ t result, emit a frame = ok result ∧ AttemptEffect s path old fresh a frame t result ∧
      PrivateRun live initial t := by
  have linked : PrivateRun live initial (attach s path old a) := by
    unfold attach
    split
    · exact .link before empty
    · exact before
  have ready : PrivateRun live initial (unbind (attach s path old a) path a) := by
    unfold unbind
    split
    · exact .remove linked
    · exact linked
  simp only [AttemptEffect,emit,← show reuseLink a frame =
    (a.linked && decide (a.loaded = some frame.val)) from rfl]
  split
  · exact ⟨_,_,rfl,⟨rfl,rfl⟩,linked⟩
  next miss =>
    split
    next create =>
      obtain ⟨done,rest,out,run,post⟩ := ByteWrite.exactWrite a.events [] frame
      have pre : ∃ tail, out ++ tail = frame.val := by
        cases done <;> simp at post
        · exact post
        · exact ⟨[],by simp [post]⟩
      have small : out.length ≤ Usize.max := by
        obtain ⟨tail,h⟩ := pre
        have bound := frame.property
        rw [← h,List.length_append] at bound
        omega
      have clear : (unbind (attach s path old a) path a).names path = none := by
        cases link : a.linked <;> simp [unbind,attach,link,empty] at create ⊢
        simp [create.1]
      have init := PrivateRun.create ready clear (exclusive miss create)
      have wrote := PrivateRun.write init (path := path) (id := fresh) (by simp)
        (some (alloc.vec.Vec.from out small))
      rw [run,bind_ok]
      refine ⟨_,_,rfl,⟨done,rest,out,small,rfl,pre,rfl,rfl⟩,?_⟩
      simpa [storePrefix] using wrote
    next => exact ⟨_,_,rfl,⟨rfl,rfl⟩,ready⟩

theorem privateUnit {live initial s} (before : PrivateRun live initial s)
    (path old fresh : Nat) (trace : Nat → FileAttempt) (i : Index) (frame : Buffer)
    (empty : s.names path = none)
    (exclusive : ¬ live fresh) :
    ∃ t result, AttemptEffect s path old fresh (trace i.val) frame t result ∧
      replica.emit_unit (unitSink trace frame) () i = ok (status result.isSome,()) ∧
      PrivateRun live initial t ∧ ∀ k, live k → t.bytes k = initial k := by
  obtain ⟨t,r,exec,effect,after⟩ := privateAttempt before path old fresh (trace i.val)
    frame empty (fun _ _ => exclusive)
  refine ⟨t,r,effect,?_,after,(privateInvariant after).2⟩
  rw [unitSpec]
  cases good : acceptedSlot (trace i.val) frame with
  | true =>
    rw [acceptedOutput _ _ good,Result.ok.injEq] at exec
    subst r
    rfl
  | false =>
    rw [rejectedOutput _ _ good,Result.ok.injEq] at exec
    subst r
    rfl

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
