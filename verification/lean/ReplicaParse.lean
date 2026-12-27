import ReplicaUnknownScan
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

def decimal (s : Payload) := s.foldl (fun a b => 10*a + (b.toNat - 48)) 0

theorem decimalDigits (k n : Nat) (fits : n < 10^k) :
    decimal (digits k n).reverse = n := by
  induction k generalizing n with
  | zero => simp at fits; simp [digits,decimal]; omega
  | succ k ih =>
    rw [pow_succ] at fits
    have prev := ih (n/10) (by omega)
    unfold decimal at *
    rw [digits,List.reverse_cons,List.foldl_append,prev]
    simp
    omega

def parseName (bs : Payload) : Option Gen :=
  let n := decimal ((bs.drop 4).take 20)
  if h : n < 2^64 then
    let tail := bs.drop 24
    let unit : UnitKind :=
      if tail.drop 2 = suffix .page then .page
      else if tail.drop 2 = suffix .log then .log
      else if tail.drop 2 = suffix .diff then .diff else .whole
    let g : Gen := (UScalar.ofNatCore n h, decide (tail.take 2 = [45,53]),unit)
    if n ≠ 0 ∧ name g = bs then some g else none
  else none

theorem parseSound {bs g} (h : parseName bs = some g) :
    g.1.val ≠ 0 ∧ name g = bs := by
  simp only [parseName] at h
  split_ifs at h <;> cases h <;> assumption

theorem parseCanonical (g : Gen) (nz : g.1.val ≠ 0) : parseName (name g) = some g := by
  have shape : (name g).drop 4 =
      (digits 20 g.1.val).reverse ++ ([45,if g.2.1 then 53 else 51] ++ suffix g.2.2) := by
    simp [name,fixed]
  have len : (digits 20 g.1.val).reverse.length = 20 := by simp [digitsLen]
  have tail : (name g).drop 24 = [45,if g.2.1 then 53 else 51] ++ suffix g.2.2 := by
    rw [show 24 = 4 + 20 by rfl,← List.drop_drop,shape]
    exact (show ∀ a b : Payload, a.length = 20 → (a ++ b).drop 20 = b by intro a b e; rw [← e]; simp) _ _ len
  have bound : g.1.val < 2^64 := g.1.hBounds
  have number : decimal (((name g).drop 4).take 20) = g.1.val := by
    rw [shape]
    have eq : ∀ a b : Payload, a.length = 20 → (a ++ b).take 20 = a := by
      intro a b e; rw [← e]; simp
    rw [eq _ _ len,decimalDigits _ _ (by omega)]
  have word : (UScalar.ofNatCore g.1.val bound : Word) = g.1 := UScalar.eq_of_val_eq rfl
  simp only [parseName,number,dite_eq_left bound,tail,word]
  rcases g with ⟨n,w,u⟩
  change n.val ≠ 0 at nz
  cases w <;> cases u <;> simp [suffix,nz]

theorem parseIff {bs g} : parseName bs = some g ↔ g.1.val ≠ 0 ∧ name g = bs := by
  refine ⟨parseSound,?_⟩
  rintro ⟨nz,rfl⟩
  exact parseCanonical g nz

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
