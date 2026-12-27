import ReplicaFormat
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

def unitText : UnitKind → String
  | .whole => ""
  | .page => "-p"
  | .log => "-l"
  | .diff => "-d"

def decimalText (xs : Payload) := String.ofList (xs.map fun x => Char.ofNat x.toNat)

theorem decimalBytes (xs : Payload) (h : ∀ x ∈ xs, x.toNat < 128) :
    (decimalText xs).toByteArray = xs.toByteArray := by
  unfold decimalText
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at h
    have enc : ∀ b : UInt8, b.toNat < 128 → [Char.ofNat b.toNat].utf8Encode = [b].toByteArray := by
      decide +kernel
    simp only [List.map_cons,String.toByteArray_ofList,List.utf8Encode_cons,enc x h.1]
    rw [show x::xs = [x] ++ xs by rfl,List.toByteArray_append]
    simp only [String.toByteArray_ofList] at ih
    rw [ih h.2]

def assembleName (g : Gen) (ds : List Std.U8) :=
  "gen-" ++ decimalText (raw ds.reverse) ++ "-" ++
    (if g.2.1 then "5" else "3") ++ unitText g.2.2

theorem assembleNameEq (g : Gen) (ds : List Std.U8)
    (hd : raw ds = digits 20 g.1.val) :
    (assembleName g ds).toByteArray.data.toList = ReplicaName.name g := by
  have rev : raw ds.reverse = (digits 20 g.1.val).reverse := by
    rw [← hd]; simp [raw]
  have ascii : ∀ x ∈ (digits 20 g.1.val).reverse, x.toNat < 128 := by
    simpa using asciiDigits 20 g.1.val
  have unitEq : (unitText g.2.2).toByteArray.data.toList = suffix g.2.2 := by
    cases g.2.2 <;> rfl
  have flag : (if g.2.1 then "5" else "3").toByteArray.data.toList =
      [if g.2.1 then (53 : UInt8) else 51] := by cases g.2.1 <;> rfl
  have pre : "gen-".toByteArray.data.toList = [103,101,110,45] := rfl
  have dash : "-".toByteArray.data.toList = [45] := rfl
  simp only [assembleName,rev,String.toByteArray_append,decimalBytes _ ascii,
    ByteArray.data_append,Array.toList_append,List.toList_data_toByteArray,
    unitEq,flag,pre,dash,ReplicaName.name,fixed,List.append_assoc]
  rfl

def generationString (g : Gen) : Result String := do
  let ds ← emitDigits 20 g.1
  ok (assembleName g ds)

theorem stringRoundTrip (g : Gen) (nz : g.1.val ≠ 0) :
    ∃ s, generationString g = ok s ∧ s.toByteArray.data.toList = ReplicaName.name g ∧
      strictName s.toByteArray.data.toList = some g := by
  obtain ⟨ds,e,h⟩ := emitEq 20 g.1
  refine ⟨assembleName g ds, by simp [generationString,e], assembleNameEq g ds h, ?_⟩
  rw [assembleNameEq g ds h,strictNameEq]
  have a := readCanonical g nz
  rwa [readEq,Result.ok.injEq] at a

theorem stringUnique (a b : Gen) (ha : a.1.val ≠ 0) (hb : b.1.val ≠ 0)
    (eq : generationString a = generationString b) : a = b := by
  obtain ⟨s,hs,_,ps⟩ := stringRoundTrip a ha
  obtain ⟨t,ht,_,pt⟩ := stringRoundTrip b hb
  rw [hs,ht,Result.ok.injEq] at eq
  subst t
  exact Option.some.inj (ps.symm.trans pt)

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
