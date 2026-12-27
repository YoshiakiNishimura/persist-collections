import ReplicaNamedRead
import ReplicaEmit
import ReplicaPartKeys
import ReplicaParts
import ReplicaDecimalSlots
import ReplicaManifestNames
import ReplicaBoundPin
import ReplicaStageRetry
import ReplicaIdentityChecks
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
namespace HeldRoot

theorem traceBound (js : List Nat) (frame : Buffer) (attempt : Nat → FileAttempt)
    (get : Nat → ReplicaVote.Item) (bad : Nat → Bool)
    (writes : ∀ j ∈ js, ∃ out, emit (attempt j) frame = ok (some out))
    (stable : ∀ j ∈ js, bad j = false →
      (get j).map (fun v => v.val) = some frame.val) :
    ∃ k, Emitted frame (js.map attempt) (js.map get) k ∧ k ≤ (js.map bad).count true := by
  induction js with
  | nil => exact ⟨0,.nil,by simp⟩
  | cons j js ih =>
    obtain ⟨out,run⟩ := writes j (by simp)
    obtain ⟨k,tail,bound⟩ := ih (fun l h => writes l (by simp [h]))
      (fun l h => stable l (by simp [h]))
    refine ⟨_,.cons (attempt j) out (get j) run tail,?_⟩
    rw [List.map_cons,List.count_cons,emitSpec _ _ _ run]
    cases h : bad j with
    | false => simp [stable j (by simp) h,bound]
    | true => simp; split <;> omega

structure PartMedia where
  keys : List PartKey
  read : PartKey → ReplicaSize.Row
  attempt : PartKey → FileAttempt
  bad : PartKey → Bool

structure StoredFrame (m : PartMedia) (five : Bool) (i : Nat) (frame : Buffer) : Prop where
  writes : ∀ j, j < (width five).val → ∃ out, emit (m.attempt (i,j)) frame = ok (some out)
  stable : ∀ j, j < (width five).val → m.bad (i,j) = false →
    (i,j) ∈ m.keys ∧ (m.read (i,j)).1.map (fun n => n.val) = some frame.len.val ∧
    (m.read (i,j)).2.map (fun v => v.val) = some frame.val
  budget : 2 * ((List.range (width five).val).map (fun j => m.bad (i,j))).count true <
    (width five).val

theorem mediaTrace {m five i frame} (h : StoredFrame m five i frame) :
    ∃ (attempts : List FileAttempt) (k : Nat), attempts.length = (width five).val ∧
      Emitted frame attempts (projected m.keys m.read i five frame.len).val k ∧ 2*k < attempts.length := by
  obtain ⟨k,trace,bound⟩ := traceBound (List.range (width five).val) frame
    (fun j => m.attempt (i,j))
    (fun j => withSize frame.len (if (i,j) ∈ m.keys then some (m.read (i,j)) else none))
    (fun j => m.bad (i,j)) (fun j hj => h.writes j (List.mem_range.mp hj))
    (by
      intro j hj good
      obtain ⟨mem,sz,bytes⟩ := h.stable j (List.mem_range.mp hj) good
      simp only [mem, ↓reduceIte,withSize,Option.bind_some,sz,bytes])
  refine ⟨(List.range (width five).val).map (fun j => m.attempt (i,j)),k,by simp,?_,?_⟩
  · simpa [projected,collectSlots] using trace
  rw [List.length_map,List.length_range]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 bound) h.budget

structure OnDisk (m : PartMedia) (head : Word) (five : Bool) (crc : Checksum)
    (i : Nat) (r : Part) (e : Edit) (b frame : Buffer) : Prop where
  pos : r.index.val = i
  origin : replica.valid_origin r.origin head = ok true
  len : r.len.val = b.val.length
  sum : r.sum = crc (raw b.val)
  body : raw b.val = e.body
  built : ∃ a, replica.frame_tag r.origin r.index = ok a ∧
    frame.val = (Array.to_slice a).val ++ b.val
  media : StoredFrame m five i frame

def attachSlots (m : PartMedia) (five : Bool) (r : Part) (size : Size) : Part :=
  { r with slots := projected m.keys m.read r.index.val five size }

theorem soundOfBudget {m head five crc i r e b frame}
    (h : OnDisk m head five crc i r e b frame) :
    SoundPart head five crc i (attachSlots m five r frame.len) e b frame.len := by
  obtain ⟨attempts,k,configured,trace,budget⟩ := mediaTrace h.media
  refine fromEmits (r := attachSlots m five r frame.len) h.pos h.origin h.len h.sum h.body h.built configured ?_ budget
  simpa only [attachSlots,h.pos] using trace

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
