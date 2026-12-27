import ReplicaGroup

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage ReplicaName ReplicaNamespace
open scoped Classical
noncomputable section
open ByteWrite (Events)
open ReplicaAdapter ReplicaPipeline
open Adaptive.TypedGraph
open Adaptive.TypedGraph.AdaptiveReplication
open PersistCollections RepeatedRecoveryCTL RecoveryCTL.Mode
open MigrationCTL (Side engine)
open Replication (chosen bundle)
open Planner.Folding (source)
/-- For a selected new generation the current trace supplies eligibility.
    A surviving source instead needs its own historical publication. -/
theorem selectedOutcome (w : MigrationCTL.Window) (five kept : Bool) (fuel n : Nat)
    (target : Gen)
    (id : target.1.val = if Replication.visible (phase w five fuel) kept then n+1 else n)
    (fresh : target.1.val = n+1) :
    outcome five fuel ≠ .Rejected ∧ (outcome five fuel = .Uncertain → kept = true) := by
  rw [ReplicaAdapter.visible] at id
  cases eq : outcome five fuel <;> rw [eq] at id <;> cases kept <;> simp_all


theorem wholeRestart {c q w p last} (h : History c q (w,p,running) last)
    {n} {xs : List Gen} (prior : Live n xs) (x : Gen) (fresh : x.1.val = n+1)
    (kept removed : Bool) (items : List (Name (Bool × UnitKind)))
    (order : (cut xs x n p kept removed).Perm (publicEntries items))
    (five : Bool) (uniform : ∀ y ∈ publicEntries items, y.2.1 = five)
    (attrs : Side → Payload) :
    let ys := publicEntries items
    let side := chosen p kept
    let v := MigrationCTL.version w side
    inspect Prod.fst none [] items = ok (some ys) ∧
    ∃ target ∈ ys, replica.newest source ys = ok (some target) ∧
      target.1.val = (if Replication.visible p kept then n+1 else n) ∧
      (target.2.2 = .whole →
      ∀ (f : PairDigest) (pre body : Buffer) (attempt : Nat → Attempt)
        (other : replica.Barrier → Bool) (result : replica.Outcome)
        (rows : List ReplicaSize.Row) (inner : Payload → Option Replication.Bundle),
      raw pre.val = name target → result ≠ .Rejected →
      rows.length = (width five).val → inner (raw body.val) = some (bundle w n attrs side) →
      ∃ a, replica.seal_trailer pairAdapter f pre body = ok a ∧
        let trailer := Array.to_slice a
        replica.publish (barriers other (fun i => completed (attempt i) pre body trailer))
          () five = ok (result,()) →
        2 * faults (fun i => output (attempt i) pre body trailer) 0 rows < rows.length →
        let debris := (ys.filter fun y => decide (y ≠ target)).map fun y => y.1.val
        ∃ (g : Replication.Group _ (bundle w n attrs side)) (rep : Concrete g)
          (len : Word) (size : Size) (slots : Slots),
          g.envelope = wire f (name target) (raw body.val) ∧
          g.decode = dec f (name target) inner ∧ rep.five = target.2.1 ∧
          len.val = size.val ∧ slots.val = rows.map (ReplicaSize.gated len) ∧
          rep.slots = exactSlots size slots ∧ ReplicaVote.read rep = ok (some (bundle w n attrs side)) ∧
          Replication.openHead target.1.val debris g v.number = some (attrs side,v) ∧
          v.value.Valid ∧ Above v last ∧ AG engine (w,p,recovered side) (guarantee engine last)) := by
  intro ys side v
  have live := Live.enumerate (atCut prior x fresh p kept removed) order
  obtain ⟨_,_,target,listed,id,lt⟩ := ReplicaNamespace.invariant live
  have newest : replica.newest source ys = ok (some target) := by
    obtain ⟨out,run,mx⟩ := headSpec ys
    cases out with
    | none => change ys=[] at mx; change target ∈ ys at listed; simp [mx] at listed
    | some y =>
      by_cases eq : y=target
      · rwa [eq] at run
      exact (not_lt_of_ge (mx.2 target listed) (by rw [id]; exact lt y mx.1 eq)).elim
  refine ⟨accepted Prod.fst items live five uniform,target,listed,newest,id,?_⟩
  intro _ f pre body attempt other result rows inner named nonrej configured codec
  obtain ⟨a,enc,derive⟩ := commitGroup f pre body five attempt other result rows configured nonrej inner codec
  refine ⟨a,enc,?_⟩
  intro trailer run budget debris
  obtain ⟨len,g,rep,size,s,env,decoder,wid,sz,io,slots,read⟩ := derive run budget
  have old : ∀ i ∈ debris, i ≤ n := by
    intro i hi
    obtain ⟨y,mem,rfl⟩ := List.mem_map.mp hi
    obtain ⟨m,ne⟩ := List.mem_filter.mp mem
    have bound := lt y m (of_decide_eq_true ne)
    split at bound <;> omega
  have recoveredHead := Replication.recovery (erase h) kept n debris old attrs g
  rw [named] at env decoder
  exact ⟨g,rep,len,size,s,env,decoder,wid.trans (uniform target listed).symm,sz,io,slots,
    read,by rw [id]; exact recoveredHead.1,recoveredHead.2.1,recoveredHead.2.2.1,
    (restartSafety h kept).2⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
