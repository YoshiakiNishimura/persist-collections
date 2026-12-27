import ReplicaInode
namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage
open Adaptive.TypedGraph
open ReplicationUnits (Edit Data literal header)
open Planner.Folding (source)
open scoped Classical
noncomputable section
open ReplicaAdapter ReplicaPipeline ReplicaName ReplicaNamespace

def UniqueSlots (w : Nat) (ids : Nat → Nat) : Prop :=
  ∀ i j, i < w → j < w → ids i = ids j → i = j

def reuseLink (a : FileAttempt) (frame : Buffer) :=
  a.linked && decide (a.loaded = some frame.val)

def pickId (old fresh : Nat → Nat) (trace : Nat → FileAttempt) (frame : Buffer) (i : Nat) :=
  if reuseLink (trace i) frame then old i else fresh i

theorem fallbackCreate {a frame} (okSlot : acceptedSlot a frame = true)
    (miss : reuseLink a frame ≠ true) :
    a.created = true ∧ (a.linked = true → a.removed = true) ∧ a.synced = true := by
  cases link : a.linked <;> by_cases same : a.loaded = some frame.val <;>
    simp [acceptedSlot,reuseLink,link,same,freshOK] at okSlot miss ⊢ <;> tauto

inductive LinkHistory (five : Bool) : (Nat → Nat) → Prop where
  | base {old} (valid : UniqueSlots (width five).val old) : LinkHistory five old
  | step {old fresh trace frame} (prior : LinkHistory five old)
      (run : replica.emit_slots (unitSink trace frame) () five = ok (.Ok (),()))
      (created : ∀ i j, i < (width five).val → j < (width five).val →
        (trace i).created = true → (trace j).created = true →
        fresh i = fresh j → i = j)
      (apart : ∀ i j, i < (width five).val → j < (width five).val →
        (trace i).created = true → fresh i ≠ old j) :
      LinkHistory five (pickId old fresh trace frame)

theorem linkUnique {five ids} (h : LinkHistory five ids) :
    UniqueSlots (width five).val ids := by
  induction h with
  | base valid => exact valid
  | @step old fresh trace frame prior run created apart ih =>
    intro i j hi hj eq
    have fallback := fun k (hk : k < (width five).val) => fallbackCreate ((slotSuccess trace frame five).mp run k (List.mem_range.mpr hk))
    unfold pickId at eq
    split at eq <;> split at eq
    · exact ih i j hi hj eq
    · exact False.elim (apart j i hj hi (fallback j hj ‹_›).1 eq.symm)
    · exact False.elim (apart i j hi hj (fallback i hi ‹_›).1 eq)
    · exact created i j hi hj (fallback i hi ‹_›).1 (fallback j hj ‹_›).1 eq


def linkedLayout (fs : Inodes) (d : Storage) (paths : Nat → Nat → Nat)
    (history : ∀ n, LinkHistory d.five (paths n))
    (budget : 2 * fs.bad.length < (width d.five).val) : Layout fs d where
  ids n := (List.range (width d.five).val).map (paths n)
  distinct n := List.Nodup.map_on (fun i hi j hj =>
    linkUnique (history n) i j (List.mem_range.mp hi) (List.mem_range.mp hj)) List.nodup_range
  size n := by simp
  budget := budget

theorem linkedRestart {fs diff head s os d rs paths history budget}
    (writer : Writer diff head s os) (out : writeEdits d 0 os (entries s) = some rs)
    (installed : Installed (linkedLayout fs d paths history budget) 0 os (entries s))
    (pub : StagedPlan d.five (fullPlan d.crc s os)) :
    ∃ (g : Replication.Group Manifest (fullPlan d.crc s os)) (v : Concrete g),
      v.five = d.five ∧ readFull v head diff d = ok (some (raw s.current.val)) :=
  inodeRestart writer out installed pub

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
