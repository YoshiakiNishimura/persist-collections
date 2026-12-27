import ReplicaSplicedMask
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

namespace Reopened
variable {diff : Bool}

theorem reuseRenewable (s : Ledger diff) (changes : List Change) (cut : Nat)
    (h : Renewable s.now) : Renewable (applyReuse s changes cut).now := by
  refine ⟨(applyReuse s changes cut).now.image.backed,?_⟩
  intro mask damage budget
  have stable := unchanged (s := s.inventory) (p := ⟨diff,s.now⟩)
    List.mem_cons_self changes cut
  have files := observeLive s.now.image stable mask damage
  change CrashRounds diff s.now.world.generations
    (observeRound (replaceDisk s.now.image.base (changed s.inventory changes cut))
      s.now.world.round mask damage) s.now.world.last
  rw [files]
  exact h.2 mask damage budget

def renews (s t : Ledger diff) :=
  Renewable s.now ∨ t.now.world.round.head ≠ s.now.world.round.head → Renewable t.now

theorem freshCycle (s : Ledger diff) (c : Cycle s) :
    ∃ e v, cycleStep s c e v ∧ renews s v := by
  obtain ⟨e,t,hit,step,_,renew⟩ := physicalStepFresh s.now c.request
  let a := enqueue s t step
  let b := retry a c.identity (c.cleanup e) c.index
  have now : b.now = t := (retrySpec a c.identity (c.cleanup e) c.index).1
  refine ⟨e,applyReuse b c.changes c.cut,⟨t,step,hit,rfl⟩,?_⟩
  intro prior
  apply reuseRenewable
  change Renewable s.now ∨ b.now.world.round.head ≠ s.now.world.round.head at prior
  rw [now] at prior ⊢
  exact renew prior

theorem freshExecution (s : Ledger diff) (actions : List (Policy diff)) :
    ∃ log v, Execution s actions log v ∧ ReaderSafe s v ∧ renews s v := by
  induction actions generalizing s with
  | nil =>
    exact ⟨[],s,.nil s,(allExecutions (.nil s)).1,fun h => h.resolve_right (fun ne => ne rfl)⟩
  | cons act rest ih =>
    obtain ⟨e,u,step,one⟩ := freshCycle s (act s)
    obtain ⟨log,v,tail,_,more⟩ := ih u
    have run : Execution s (act::rest) ((e,u)::log) v := .cons step tail
    refine ⟨_,_,run,(allExecutions run).1,?_⟩
    intro prior
    apply more
    by_cases eq : v.now.world.round.head = u.now.world.round.head
    · rw [eq] at prior
      exact Or.inl (one prior)
    · exact Or.inr eq

theorem freshOpen {s t : Ledger diff} {actions log}
    (run : Execution s actions log t) (fresh : Renewable t.now)
    (bad : List Nat) (damage : PartKey → ReplicaSize.Row) (fault : Nat → ReplicaSize.Row)
    (parts : withinBudget t.now.image.base t.now.world.round bad)
    (budget : 2 * localFaults (snapshotOf t.now.image.base bad) t.now.image.src.first
      t.now.world.round.store.five < (width t.now.world.round.store.five).val) :
    let w := t.now.world
    let img := t.now.image
    let rows := manifestResponse img.base img.src.first bad fault
    ReaderSafe s t ∧ ∃ (g : Replication.Group Manifest w.round.plan) (v : Concrete g)
      (len : Word) (size : Size) (slots : ReplicaVote.Slots),
      v.five = w.round.store.five ∧ len.val = size.val ∧
      slots.val = ((List.range (width w.round.store.five).val).map rows).map (ReplicaSize.gated len) ∧
      v.slots = exactSlots size slots ∧ ReplicaVote.read v = ok (some w.round.plan) ∧
      ∀ tails listing, listing.Perm (dirents w.generations tails) →
      ∀ ghost (other : ImageReader),
        let files := folderFiles (withManifest img.base rows).folder img.base.path
          (snapshotOf img.base bad) w.round.store.five w.round.plan.parts.length damage
        readSelected s.now.world.round.head
          (earlyScan (imageEvents listing) (imageEvents listing).length)
          (Function.update other (roundGen diff w.round)
            (readNamedFull files ghost v w.round.head diff w.round.store)) =
          ok ([roundGen diff w.round],some (raw w.round.bytes.val)) := by
  intro w img rows
  obtain ⟨safe,floor,_⟩ := executionFloor run
  obtain ⟨g,v,len,size,slots,files,voted,policy,sz,io,actual,_,_,read⟩ :=
    sharedRecovery fresh img.src bad fault damage parts budget
  refine ⟨safe,g,v,len,size,slots,policy,sz,io,actual,voted,?_⟩
  intro tails listing perm ghost other
  dsimp only
  have bytes := (read ghost).1
  rw [files] at bytes
  rw [singleRead _ _ _ _ _ (floor.2.2 tails listing perm).1,Function.update_self]
  rw [bytes]
  simp [w]

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
