import ReplicaLayoutSlices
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
open MigrationCTL.Phase

theorem asciiDigits (k n : Nat) : ∀ x ∈ digits k n, x.toNat < 128 := by
  induction k generalizing n with
  | zero => simp [digits]
  | succ k ih =>
    rw [digits,List.forall_mem_cons]
    refine ⟨?_,ih _⟩
    simp
    omega

theorem asciiName (g : Gen) : ∀ x ∈ name g, x.toNat < 128 := by
  have h := asciiDigits 20 g.1.val
  cases hk : g.2.2 <;> cases hf : g.2.1 <;>
    simp [name,fixed,hk,hf,suffix] <;> grind

theorem asciiValid (xs : Payload) (h : ∀ x ∈ xs, x.toNat < 128) :
    xs.toByteArray.IsValidUTF8 := by
  induction xs with
  | nil => exact ByteArray.isValidUTF8_empty
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h
    have enc : ∀ b : UInt8, b.toNat < 128 → [Char.ofNat b.toNat].utf8Encode = [b].toByteArray := by
      decide +kernel
    rw [show x::xs = [x] ++ xs by rfl,List.toByteArray_append,← enc x h.1]
    exact ByteArray.isValidUTF8_utf8Encode.append (ih h.2)

def strictName (xs : Payload) :=
  (String.fromUTF8? xs.toByteArray).bind fun s => parseName s.toByteArray.data.toList

theorem strictNameEq (xs : Payload) : strictName xs = parseName xs := by
  unfold strictName String.fromUTF8?
  split
  · simp [String.fromUTF8]
  next invalid =>
    cases e : parseName xs with
    | none => rfl
    | some g =>
      have h := (readSound ((readEq xs).trans (congrArg Result.ok e))).2
      exact (invalid (asciiValid xs (h ▸ asciiName g))).elim

-- Classification rejects invalid encoding before lock, staging or directory checks.
def classifyBytes (xs : Payload) (dir : Bool) (s : DirectoryCursor) :=
  decimalProduce ((String.fromUTF8? xs.toByteArray).map (fun n => n.toByteArray.data.toList),dir) s

theorem classifyBytesEq (xs : Payload) (dir : Bool) (s : DirectoryCursor) :
    classifyBytes xs dir s =
      if xs.toByteArray.IsValidUTF8 then kernelProduce (some xs,dir) s
      else ok (some (.Err 0),s) := by
  unfold classifyBytes String.fromUTF8?
  split <;> simp [String.fromUTF8,decimalStep,kernelProduce]

theorem acceptedBytes (b : Buffer) (g : Gen) (h : checkedName b = ok (some g)) :
    (raw b.val).toByteArray.IsValidUTF8 ∧ strictName (raw b.val) = some g := by
  rw [checkedNameEq] at h
  have shape := (readSound ((readEq _).trans h)).2
  exact ⟨asciiValid _ (shape ▸ asciiName g), (strictNameEq _).trans (by simpa using h)⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
