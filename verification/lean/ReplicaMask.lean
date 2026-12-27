import ReplicaRenew
namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage
open Adaptive.TypedGraph
open ReplicationUnits (Edit Data literal header)
open Planner.Folding (source)
open scoped Classical
noncomputable section
open ReplicaAdapter ReplicaPipeline ReplicaName ReplicaNamespace

def mirrors (trace : Nat → FileAttempt) (frame : Buffer) (i : Nat) :
    List Bool → List ReplicaVote.Item → Prop
  | [], [] => True
  | bad::bs, x::xs =>
      (bad = false → emit (trace i) frame = ok (x.map fun v => v.val)) ∧
      mirrors trace frame (i+1) bs xs
  | _, _ => False

theorem maskBound {trace frame i bs xs}
    (reads : mirrors trace frame i bs xs)
    (all : ∀ j ∈ List.range' i bs.length, acceptedSlot (trace j) frame = true) :
    xs.length = bs.length ∧ damaged frame xs ≤ bs.count true := by
  induction bs generalizing xs i with
  | nil => cases xs <;> simp_all [mirrors,damaged]
  | cons b bs ih =>
    cases xs with
    | nil => simp [mirrors] at reads
    | cons x xs =>
      rw [mirrors] at reads
      rw [List.length_cons,List.range'_succ] at all
      obtain ⟨size,bound⟩ := ih reads.2 (fun j hj => all j (List.mem_cons_of_mem _ hj))
      have first := acceptedOutput _ _ (all i (by simp))
      refine ⟨by simp [size],?_⟩
      cases b
      · have eq := (reads.1 rfl).symm.trans first
        rw [Result.ok.injEq] at eq
        unfold damaged at *
        rw [List.filter_cons,eq]
        simpa using bound
      · unfold damaged at *
        rw [List.filter_cons]
        split <;> simp at * <;> omega

structure DiskMask (d : Storage) where
  bits : List Bool
  size : bits.length = (width d.five).val
  budget : 2 * bits.count true < bits.length

def Covered {d : Storage} (mask : Nat → DiskMask d) : Nat → List Word → List Edit → Prop
  | n, o::os, e::es =>
    (∀ (i : Size), i.val = n → ∀ hx,
      mirrors (d.attempts n) (asFrame o i e.body hx) 0 (mask n).bits (d.observed n).val) ∧
    Covered mask (n+1) os es
  | _, _, _ => True

theorem maskLive {d n os es rs} (mask : Nat → DiskMask d) (cover : Covered mask n os es)
    (run : writeEdits d n os es = some rs) : SurvivingEdits d n os es := by
  induction es generalizing os n rs with
  | nil => cases os <;> simp [SurvivingEdits]
  | cons e es ih =>
    cases os with
    | nil => trivial
    | cons o os =>
      rw [Covered] at cover
      rw [writeEdits] at run
      cases one : writeRecord d n o e.body <;> simp [one] at run
      cases tail : writeEdits d (n+1) os es <;> simp [tail] at run
      refine ⟨?_,ih cover.2 tail⟩
      unfold writeRecord at one
      split at one <;> try contradiction
      split at one <;> try contradiction
      dsimp only at one
      split at one <;> try contradiction
      rename_i hn hx success
      have all := (slotSuccess _ _ _).mp success
      rw [← (mask n).size,List.range_eq_range'] at all
      obtain ⟨len,bound⟩ := maskBound (cover.1 (UScalar.ofNatCore n hn) rfl hx) all
      refine ⟨len.trans (mask n).size,?_⟩
      intro i hi small
      have eq : i = UScalar.ofNatCore n hn := UScalar.eq_of_val_eq hi
      subst i
      rw [← (mask n).size]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ bound) (mask n).budget

theorem maskedRestart {diff head s os d rs} (writer : Writer diff head s os)
    (out : writeEdits d 0 os (entries s) = some rs)
    (mask : Nat → DiskMask d) (cover : Covered mask 0 os (entries s))
    (pub : StagedPlan d.five (fullPlan d.crc s os)) :
    ∃ (g : Replication.Group Manifest (fullPlan d.crc s os)) (v : Concrete g),
      v.five = d.five ∧ readFull v head diff d = ok (some (raw s.current.val)) :=
  (repeatRead (.start writer out (maskLive mask cover out) pub)).2.2.2

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
