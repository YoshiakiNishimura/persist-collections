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

def decimalStep (n : Nat) (c : Char) := n * 10 + (c.toNat - 48)

theorem decimalLeft (fuel n : Nat) (tail : List Char) (enough : n < fuel) :
    (Nat.toDigitsCore 10 fuel n tail).foldl decimalStep 0 = tail.foldl decimalStep n := by
  induction fuel generalizing n tail with
  | zero => omega
  | succ fuel ih =>
    have table : ∀ i : Fin 10, (Nat.digitChar i.val).toNat - 48 = i.val := by decide
    have step : decimalStep (n / 10) (Nat.digitChar (n % 10)) = n := by
      unfold decimalStep
      rw [show (Nat.digitChar (n % 10)).toNat - 48 = n % 10 from table ⟨_,by omega⟩]
      omega
    simp only [Nat.toDigitsCore]
    split
    next h => rw [h] at step; rw [List.foldl_cons,step]
    next h => rw [ih _ _ (by omega),List.foldl_cons,step]

theorem readDecimal (n : Nat) :
    (toString n).toList.foldl decimalStep 0 = n := by
  change (String.ofList (Nat.toDigits 10 n)).toList.foldl decimalStep 0 = n
  rw [String.toList_ofList]
  exact decimalLeft (n+1) n [] (by omega)

theorem partKey {i j a b : Nat} (ha : a < 5) (hb : b < 5)
    (eq : partBytes i a = partBytes j b) : i = j ∧ a = b := by
  unfold partBytes at eq
  simp only [Array.toList_inj] at eq
  have same : ("part-" ++ toString i ++ "-" ++ toString a) = ("part-" ++ toString j ++ "-" ++ toString b) := String.toByteArray_inj.mp (by ext1; exact eq)
  have chars := congrArg String.toList same
  have single : ∀ k : Fin 5, (toString k.val).toList = [Nat.digitChar k.val] := by decide
  have digit : ∀ k : Fin 5, (Nat.digitChar k.val).toNat = 48 + k.val := by decide
  simp only [String.toList_append,single ⟨a,ha⟩,single ⟨b,hb⟩] at chars
  have rev := congrArg List.reverse chars
  simp only [List.reverse_append,List.reverse_singleton,List.singleton_append,List.cons.injEq] at rev
  have h := congrArg Char.toNat rev.1
  rw [digit ⟨a,ha⟩,digit ⟨b,hb⟩] at h
  have ab : a = b := Nat.add_left_cancel h
  subst b
  simp only [List.append_cancel_right_eq,List.append_cancel_left_eq] at chars
  exact ⟨(readDecimal i).symm.trans ((congrArg (fun l : List Char => l.foldl decimalStep 0) chars).trans (readDecimal j)),rfl⟩

abbrev PartKey := Nat × Nat

def partFiles (keys : List PartKey) (read : PartKey → ReplicaSize.Row) :=
  partEntries (keys.map fun k => (k.1,k.2,read k))

def openPart (files : Contents) (k : PartKey) :=
  (files.find? fun f => f.1 == partBytes k.1 k.2).map Prod.snd

theorem openPartEq {keys : List PartKey} {read : PartKey → ReplicaSize.Row}
    {files extra : Contents} (layout : files.Perm (partFiles keys read ++ extra))
    (short : ∀ f ∈ extra, f.1.length ≤ 1)
    (valid : ∀ k ∈ keys, k.2 < 5)
    (k : PartKey) (hk : k.2 < 5) :
    openPart files k = if k ∈ keys then some (read k) else none := by
  unfold openPart
  cases hit : files.find? (fun f => f.1 == partBytes k.1 k.2) with
  | none =>
    have absent : k ∉ keys := by
      intro mem
      have found : (partBytes k.1 k.2,read k) ∈ files := by
        apply layout.mem_iff.mpr
        exact List.mem_append_left _ (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨k,mem,rfl⟩,rfl⟩)
      have no := List.find?_eq_none.mp hit _ found
      simp at no
    simp [absent]
  | some f =>
    have keyEq : f.1 = partBytes k.1 k.2 := by
      have e := List.find?_some hit
      exact eq_of_beq e
    rcases List.mem_append.mp (layout.mem_iff.mp (List.mem_of_find?_eq_some hit)) with m | m
    · obtain ⟨p,mp,rfl⟩ := List.mem_map.mp m
      obtain ⟨j,mj,rfl⟩ := List.mem_map.mp mp
      obtain ⟨x,y⟩ := partKey (valid j mj) hk keyEq
      have eq : j = k := Prod.ext x y
      subst j
      simp [mj]
    · have small := short f m
      rw [keyEq] at small
      exact False.elim (Nat.not_lt.mpr small (partLong _ _))

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
