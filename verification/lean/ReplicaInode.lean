import ReplicaMask
namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage
open Adaptive.TypedGraph
open ReplicationUnits (Edit Data literal header)
open Planner.Folding (source)
open scoped Classical
noncomputable section
open ReplicaAdapter ReplicaPipeline ReplicaName ReplicaNamespace

structure Inodes where
  bad : List Nat
  stored : Nat → ReplicaVote.Item
  observed : Nat → ReplicaVote.Item
  stable : ∀ k, k ∉ bad → observed k = stored k

def Inodes.mark (fs : Inodes) (k : Nat) := decide (k ∈ fs.bad)

theorem inodeBound (fs : Inodes) (ids : List Nat) (distinct : ids.Nodup) :
    (ids.map fs.mark).count true ≤ fs.bad.length := by
  have eq : (ids.map fs.mark).count true = (ids.filter fs.mark).length := by
    clear distinct
    induction ids with
    | nil => simp
    | cons i ids ih => cases h : fs.mark i <;> simp [h,ih]
  rw [eq]
  exact (distinct.filter _).length_le_of_subset (by
    intro i hi
    simpa [Inodes.mark] using (List.mem_filter.mp hi).2)

def Placed (fs : Inodes) (trace : Nat → FileAttempt) (frame : Buffer) :
    Nat → List Nat → Prop
  | _, [] => True
  | i, k::ks => emit (trace i) frame = ok ((fs.stored k).map fun v => v.val) ∧
      Placed fs trace frame (i+1) ks

theorem inodeReads {fs trace frame i ids} (h : Placed fs trace frame i ids) :
    mirrors trace frame i (ids.map fs.mark) (ids.map fs.observed) := by
  induction ids generalizing i with
  | nil => trivial
  | cons k ids ih =>
    rw [Placed] at h
    refine ⟨fun good => ?_,ih h.2⟩
    simp only [Inodes.mark,decide_eq_false_iff_not] at good
    rw [fs.stable k good]
    exact h.1

structure Layout (fs : Inodes) (d : Storage) where
  ids : Nat → List Nat
  distinct : ∀ n, (ids n).Nodup
  size : ∀ n, (ids n).length = (width d.five).val
  budget : 2 * fs.bad.length < (width d.five).val

def Layout.mask {fs d} (l : Layout fs d) (n : Nat) : DiskMask d where
  bits := (l.ids n).map fs.mark
  size := by rw [List.length_map,l.size]
  budget := by
    rw [List.length_map,l.size]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (inodeBound fs _ (l.distinct n))) l.budget

def Installed {fs d} (l : Layout fs d) : Nat → List Word → List Edit → Prop
  | _, [], [] => True
  | n, o::os, e::es =>
    (d.observed n).val = (l.ids n).map fs.observed ∧
    (∀ (i : Size), i.val = n → ∀ hx,
      Placed fs (d.attempts n) (asFrame o i e.body hx) 0 (l.ids n)) ∧
    Installed l (n+1) os es
  | _, _, _ => False

theorem inodeCover {fs d} {l : Layout fs d} {n os es} (h : Installed l n os es) :
    Covered l.mask n os es := by
  induction es generalizing os n with
  | nil => cases os <;> trivial
  | cons e es ih =>
    cases os with
    | nil => trivial
    | cons o os =>
      rw [Installed] at h
      refine ⟨fun i hi hx => ?_,ih h.2.2⟩
      rw [h.1]
      exact inodeReads (h.2.1 i hi hx)

theorem inodeRestart {fs diff head s os d rs} {l : Layout fs d}
    (writer : Writer diff head s os) (out : writeEdits d 0 os (entries s) = some rs)
    (installed : Installed l 0 os (entries s))
    (pub : StagedPlan d.five (fullPlan d.crc s os)) :
    ∃ (g : Replication.Group Manifest (fullPlan d.crc s os)) (v : Concrete g),
      v.five = d.five ∧ readFull v head diff d = ok (some (raw s.current.val)) :=
  maskedRestart writer out l.mask (inodeCover installed) pub

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
