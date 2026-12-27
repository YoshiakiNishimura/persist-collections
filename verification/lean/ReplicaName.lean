import ReplicaSize
import ReplicaNamespace

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaName
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage ReplicaNamespace
open scoped Classical
noncomputable section

inductive UnitKind where
  | whole | page | log | diff

abbrev Gen := Entry (Bool × UnitKind)

def suffix : UnitKind → Payload
  | .whole => []
  | .page => [45,112]
  | .log => [45,108]
  | .diff => [45,100]

def digits : Nat → Nat → Payload
  | 0,_ => []
  | k+1,n => UInt8.ofNat (48+n%10) :: digits k (n/10)

def fixed (g : Gen) : Payload :=
  [103,101,110,45] ++ (digits 20 g.1.val).reverse ++ [45,if g.2.1 then 53 else 51]

def name (g : Gen) := fixed g ++ suffix g.2.2

theorem digitsLen (k n : Nat) : (digits k n).length = k := by
  induction k generalizing n <;> simp_all [digits]

theorem digitsInj (k a b : Nat) (ha : a < 10^k) (hb : b < 10^k)
    (eq : digits k a = digits k b) : a = b := by
  induction k generalizing a b with
  | zero => simp at ha hb; omega
  | succ k ih =>
    simp only [digits,List.cons.injEq] at eq
    rw [pow_succ] at ha hb
    have div := ih (a/10) (b/10) (by omega) (by omega) eq.2
    have mod := congrArg UInt8.toNat eq.1
    simp at mod
    omega

theorem fixedLen (g : Gen) : (fixed g).length = 26 := by
  simp [fixed,digitsLen]

theorem fixedInj (a b : Gen) (eq : fixed a = fixed b) :
    a.1 = b.1 ∧ a.2.1 = b.2.1 := by
  have strip (g : Gen) : (fixed g).drop 4 =
      (digits 20 g.1.val).reverse ++ [45,if g.2.1 then 53 else 51] := by
    simp [fixed]
  have rest := congrArg (List.drop 4) eq
  rw [strip,strip] at rest
  have rev := congrArg List.reverse rest
  simp at rev
  have bound (o : Word) : o.val < 10^20 :=
    lt_of_lt_of_le (show o.val < 2^64 from o.hBounds) (by decide)
  refine ⟨UScalar.eq_of_val_eq (digitsInj 20 _ _ (bound _) (bound _) rev.2),?_⟩
  have w := rev.1
  cases h : a.2.1 <;> cases j : b.2.1 <;> simp [h,j] at w ⊢

theorem prefixFixed (a b : Gen) (body other : Payload)
    (eq : name a ++ body = name b ++ other) :
    a.1 = b.1 ∧ a.2.1 = b.2.1 := by
  have take (g : Gen) (x : Payload) : (name g ++ x).take 26 = fixed g := by
    rw [name,List.append_assoc,← fixedLen g]; simp
  apply fixedInj
  rw [← take a body,← take b other,eq]

theorem liveSeparation {n : Nat} {xs : List Gen} (live : Live n xs)
    (a b : Gen) (ha : a ∈ xs) (hb : b ∈ xs) (body other : Payload) :
    name a ++ body = name b ++ other ↔ a = b ∧ body = other := by
  constructor
  · intro eq
    have id := (prefixFixed _ _ _ _ eq).1
    have same := List.inj_on_of_nodup_map (ReplicaNamespace.invariant live).1 ha hb id
    subst b
    simpa using eq
  · rintro ⟨rfl,rfl⟩; rfl

/-- The format by itself cannot distinguish these two interpretations. -/
theorem wholeOverlap (n : Word) (five : Bool) (k : UnitKind) (body : Payload) :
    name (n,five,k) ++ body = name (n,five,.whole) ++ (suffix k ++ body) := by
  simp [name,fixed,suffix]

theorem stripName (content pre out : Buffer) (length : Size)
    (size : length.val = content.val.length - pre.val.length) :
    replica.strip_frame content pre length = ok (some out) ↔
      raw content.val = raw pre.val ++ raw out.val := by
  have concat : raw pre.val ++ raw out.val = raw (pre.val ++ out.val) := by simp [raw]
  rw [concat,rawInj,stripSpec,Result.ok.injEq]
  constructor
  · intro run
    split at run
    next pass =>
      have eq := Option.some.inj run
      subst out
      have take := pass.1
      have join := List.take_append_drop pre.val.length content.val
      rw [take] at join
      simpa using join.symm
    · contradiction
  · intro eq
    have take : content.val.take pre.val.length = pre.val := by rw [eq]; simp
    have len : (content.val.drop pre.val.length).length = length.val := by simp [size]
    rw [ite_eq_left ⟨take,len⟩]
    congr 1
    ext
    simp [eq]

theorem openLive {n : Nat} {xs : List Gen} (live : Live n xs)
    (writer reader : Gen) (hw : writer ∈ xs) (hr : reader ∈ xs)
    (body : Payload) (content pre out : Buffer) (length : Size)
    (size : length.val = content.val.length - pre.val.length)
    (written : raw content.val = name writer ++ body)
    (requested : raw pre.val = name reader) :
    replica.strip_frame content pre length = ok (some out) ↔
      writer = reader ∧ body = raw out.val := by
  rw [stripName _ _ _ _ size,written,requested,liveSeparation live writer reader hw hr]

theorem layoutOverlap (a b : Gen) (x y : Payload)
    (eq : name a ++ x = name b ++ y) :
    a.1 = b.1 ∧ a.2.1 = b.2.1 ∧
    (a.2.2 = b.2.2 ∨ a.2.2 = .whole ∨ b.2.2 = .whole) := by
  obtain ⟨number,width⟩ := prefixFixed _ _ _ _ eq
  have same : fixed a = fixed b := by simp [fixed,number,width]
  rw [name,name,List.append_assoc,List.append_assoc,same,List.append_cancel_left_eq] at eq
  refine ⟨number,width,?_⟩
  cases ha : a.2.2 <;> cases hb : b.2.2 <;> simp [ha,hb,suffix] at eq ⊢

theorem separationAtCut {n : Nat} {xs : List Gen} (live : Live n xs)
    (next : Gen) (fresh : next.1.val = n+1)
    (phase : Adaptive.TypedGraph.MigrationCTL.Phase) (kept removed : Bool)
    (a b : Gen) (ha : a ∈ cut xs next n phase kept removed)
    (hb : b ∈ cut xs next n phase kept removed) (x y : Payload) :
    name a ++ x = name b ++ y ↔ a = b ∧ x = y :=
  liveSeparation (atCut live next fresh phase kept removed) a b ha hb x y

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaName
