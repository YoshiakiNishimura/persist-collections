import ReplicaAllCuts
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

def loadSlot (file : Item) (expected : Size) (success : Bool) : Option ByteWrite.Bytes :=
  match file with
  | none => none
  | some v =>
    if success ∧ expected.val ≤ vecLimit ∧ v.val.length = expected.val then some v.val else none

theorem loadSlotSpec (file : Item) (expected : Size) (loaded : Option ByteWrite.Bytes) :
    boundedLoad file expected loaded ↔ ∃ success, loaded = loadSlot file expected success := by
  constructor
  · intro h
    by_cases miss : loaded = none
    · exact ⟨false,by cases file <;> simp [loadSlot,miss]⟩
    obtain absent | ⟨v,actual,out,eq,small,chunks,size,result⟩ := h
    · contradiction
    split at result
    next ok =>
      rw [finalLen] at ok
      have complete := belowLimit chunks (by omega)
      subst out
      have len : v.val.length = expected.val := by omega
      exact ⟨true,by simp [eq,loadSlot,small,len,result]⟩
    next => contradiction
  · rintro ⟨success,rfl⟩
    cases file with
    | none => exact Or.inl rfl
    | some v =>
      simp only [loadSlot]
      split
      next h =>
        exact Or.inr ⟨v,expected,v.val,rfl,h.2.1,by rw [← h.2.2]; exact exactChunks _,
          h.2.2.symm,by simp [finalLen]⟩
      next => exact Or.inl rfl

abbrev computeLoads (d : Storage) (old : Nat → Nat → Nat) (initial : Nat → Item)
    (success : Nat → Nat → Bool) (fresh : Word) (p : PriorImage) (os : List Word)
    (xs : List DiskEdit) : Storage :=
  { d with attempts := fun i j =>
      let a := d.attempts i j
      { a with loaded := do
          let x ← xs[i]?
          if hn : i < 2^UScalarTy.Usize.numBits then
            if hx : (toEdit x).body.length ≤ vecLimit then
              loadSlot (initial (old i j)) (partFrame fresh p os i x hn hx).len (success i j)
            else none
          else none } }

theorem computedReads {live} (d : Storage) (b : Blocks live d.five) (initial : Nat → Item)
    (success : Nat → Nat → Bool) (fresh : Word) (p : PriorImage) (os : List Word)
    (xs : List DiskEdit) :
    InitialReads (d := computeLoads d b.old initial success fresh p os xs)
      b initial fresh p os 0 xs := by
  suffices ∀ n ys, xs.drop n = ys →
      InitialReads (d := computeLoads d b.old initial success fresh p os xs)
        b initial fresh p os n ys from this 0 xs (by simp)
  intro n ys
  induction ys generalizing n with
  | nil => intro; trivial
  | cons x ys ih =>
    intro eq
    have hit : xs[n]? = some x := by
      simpa using congrArg List.head? eq
    rw [InitialReads.eq_def]
    constructor
    · intro hn hx j _ _
      apply (loadSlotSpec _ _ _).mpr
      exact ⟨success n j,by simp [computeLoads,hit,hx]; split; rfl; contradiction⟩
    · apply ih
      rw [← List.drop_drop,eq]
      rfl

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
