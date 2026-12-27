import Aeneas
import ReplicaNameUTF8
namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result

theorem formatStep (n : Std.U64) :
    replica.generation_digit n ⦃ p => p.1.val = n.val / 10 ∧ p.2.val = 48 + n.val % 10 ⦄ := by
  unfold replica.generation_digit
  step
  step
  step
  step
  scalar_tac

def emitDigits : Nat → Std.U64 → Result (List Std.U8)
  | 0,_ => ok []
  | k+1,n => do
    let (q,d) ← replica.generation_digit n
    let rest ← emitDigits k q
    ok (d::rest)

theorem stepExists (n : Std.U64) :
    ∃ p, replica.generation_digit n = ok p ∧
      p.1.val = n.val / 10 ∧ p.2.val = 48 + n.val % 10 := by
  have h := formatStep n
  cases e : replica.generation_digit n <;> simp_all

open ReplicaVote ReplicaStorage ReplicaName ReplicaNamespace

theorem emitEq (k : Nat) (n : Std.U64) :
    ∃ ds, emitDigits k n = ok ds ∧ raw ds = digits k n.val := by
  induction k generalizing n with
  | zero => exact ⟨[],rfl,rfl⟩
  | succ k ih =>
    obtain ⟨⟨q,d⟩,eq,hq,hd⟩ := stepExists n
    obtain ⟨ds,es,hs⟩ := ih q
    refine ⟨d::ds,?_,?_⟩
    · simp [emitDigits,eq,es]
    · change UInt8.ofNat d.val :: raw ds = _
      simp only [digits,hs,show q.val = _ from hq,show d.val = _ from hd]

def render (g : Gen) : Result Payload := do
  let ds ← emitDigits 20 g.1
  ok ([103,101,110,45] ++ (raw ds).reverse ++ [45,if g.2.1 then 53 else 51] ++ suffix g.2.2)

theorem renderEq (g : Gen) : render g = ok (ReplicaName.name g) := by
  obtain ⟨ds,e,h⟩ := emitEq 20 g.1
  simp [render,e,h,ReplicaName.name,fixed]

theorem renderRoundTrip (g : Gen) (nz : g.1.val ≠ 0) :
    (do let bytes ← render g; readName bytes) = ok (some g) := by
  simp [renderEq,readCanonical g nz]

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
