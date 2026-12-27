import ReplicaNamedFull
import ReplicaInode
import ReplicaNamedWriter
import ReplicaNamedChain
import ReplicaManifestCTL
import ReplicaNamedBudget
import ReplicaHistoryCTL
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

theorem placedAt {fs trace frame start ids} (placed : Placed fs trace frame start ids)
    (j : Nat) (hj : j < ids.length) :
    emit (trace (start+j)) frame = ok ((fs.stored ids[j]).map fun v => v.val) := by
  induction ids generalizing start j with
  | nil => simp at hj
  | cons x xs ih =>
    rw [Placed] at placed
    cases j with
    | zero => simpa using placed.1
    | succ j =>
      have h := ih placed.2 j (by simpa using hj)
      simpa [Nat.add_assoc,Nat.add_comm 1] using h

variable {fs : Inodes} {d : Storage}

structure LocalPlacement (fs : Inodes) (d : Storage) where
  ids : Nat → List Nat
  size : ∀ i, (ids i).length = (width d.five).val
  bound : ∀ i, 2 * ((ids i).map fs.mark).count true < (width d.five).val

def fromLayout (l : Layout fs d) : LocalPlacement fs d where
  ids := l.ids
  size := l.size
  bound := fun i => lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (inodeBound fs _ (l.distinct i))) l.budget

def inodeAt (l : LocalPlacement fs d) (i j : Nat) := ((l.ids i)[j]?).getD 0

theorem mappedIds (l : LocalPlacement fs d) (i : Nat) :
    (List.range (width d.five).val).map (inodeAt l i) = l.ids i := by
  apply List.ext_getElem
  · simp [l.size]
  · intro j hj hk
    simp [inodeAt,List.getElem?_eq_getElem hk]

def inodeMedia (l : LocalPlacement fs d) (count : Nat) (damage : PartKey → ReplicaSize.Row) :
    PartMedia where
  keys := (List.range count).flatMap fun i =>
    (List.range (width d.five).val).map fun j => (i,j)
  read := fun k => observedRows fs (inodeAt l k.1) (fun j => damage (k.1,j)) k.2
  attempt := fun k => d.attempts k.1 k.2
  bad := fun k => fs.mark (inodeAt l k.1 k.2)

def healthyPlacement (l : LocalPlacement fs d) (i : Nat) (frame : Buffer) :=
  ∀ j, j < (width d.five).val → inodeAt l i j ∉ fs.bad →
    emit (d.attempts i j) frame =
      ok ((fs.stored (inodeAt l i j)).map fun v => v.val)

theorem ofPlaced (l : LocalPlacement fs d) {i frame}
    (h : Placed fs (d.attempts i) frame 0 (l.ids i)) : healthyPlacement l i frame := by
  intro j hj _
  have limit : j < (l.ids i).length := by rwa [l.size]
  simpa [inodeAt,List.getElem?_eq_getElem limit] using placedAt h j limit

theorem inodeRetention (l : LocalPlacement fs d) {count i o x r} (hi : i < count)
    (damage : PartKey → ReplicaSize.Row)
    (run : writeRecord d i o x = some r)
    (placed : ∀ idx : Size, idx.val = i → ∀ hx,
      healthyPlacement l i (asFrame o idx x hx)) :
    Retained (inodeMedia l count damage) d.five i o x := by
  constructor
  · intro idx eq hx frame j hj good
    have keyMem : (i,j) ∈ (inodeMedia l count damage).keys := by
      exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,
        List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩
    have healthy : inodeAt l i j ∉ fs.bad := by simpa [inodeMedia,Inodes.mark] using good
    have accepted : replica.emit_slots (unitSink (d.attempts i) frame) () d.five = ok (.Ok (),()) := by
      subst i
      simp only [writeRecord,dite_eq_left idx.hBounds,dite_eq_left hx] at run
      split at run
      next h => exact h
      next => contradiction
    have okSlot := (slotSuccess _ _ _).mp accepted j (List.mem_range.mpr hj)
    have stored := placed idx eq hx j hj healthy
    rw [acceptedOutput _ _ okSlot,Result.ok.injEq] at stored
    refine ⟨keyMem,?_⟩
    simp only [inodeMedia,observedRows,ite_eq_right healthy,fs.stable _ healthy]
    cases h : fs.stored (inodeAt l i j) <;> simp [h] at stored
    next v =>
      simp [fileSize,UScalar.ofNatCore_val_eq,← stored]
  · have h := l.bound i
    rw [← mappedIds l i,List.map_map] at h
    exact h

def installedFrames (l : LocalPlacement fs d) : Nat → List Word → List Edit → Prop
  | i, o::os, e::es =>
    (∀ idx : Size, idx.val = i → ∀ hx,
      healthyPlacement l i (asFrame o idx e.body hx)) ∧
    installedFrames l (i+1) os es
  | _, _, _ => True

theorem retainedFrames {l : LocalPlacement fs d} {count i os es rs} (size : i + es.length ≤ count)
    (damage : PartKey → ReplicaSize.Row)
    (run : writeEdits d i os es = some rs) (placed : installedFrames l i os es) :
    retainedList (inodeMedia l count damage) d.five i os es := by
  induction es generalizing i os rs with
  | nil => cases os <;> trivial
  | cons e es ih =>
    cases os with
    | nil => trivial
    | cons o os =>
      simp only [writeEdits,Option.bind_eq_bind,Option.bind_eq_some_iff,
        pure,Option.some.injEq] at run
      obtain ⟨r,first,tail,rest,_⟩ := run
      rw [installedFrames] at placed
      rw [List.length_cons] at size
      exact ⟨inodeRetention l (by omega) damage first placed.1,ih (by omega) rest placed.2⟩

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
