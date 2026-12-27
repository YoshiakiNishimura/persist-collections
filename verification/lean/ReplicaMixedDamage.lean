import ReplicaDistinctBudget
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

theorem robustMixedStep (s : Ledger diff) (ready : robust s.now) (a : MixedAction diff) :
    ∃ t, MixedStep s a t ∧ robust t.now := by
  cases a with
  | update act =>
    obtain ⟨e,t,step,renew⟩ := robustCycle s (act s)
    exact ⟨t,.update step,renew (.inl ready)⟩
  | observe pick =>
    obtain ⟨t,h,rows⟩ := reobserveRows ready.1 (pick s).val (pick s).property
    obtain ⟨u,rfl,pending,pins⟩ := epochLedger (s := s) h
    exact ⟨u,.observe h pending pins,h.2.2.2.1,rows ready.2⟩

theorem robustMixedRun (s : Ledger diff) (ready : robust s.now) (actions : List (MixedAction diff)) :
    ∃ log t, MixedRun s actions log t ∧ robust t.now ∧ ∀ u ∈ log, robust u.now := by
  induction actions generalizing s with
  | nil => exact ⟨[],s,.nil s,ready,by simp⟩
  | cons a rest ih =>
    obtain ⟨t,step,h⟩ := robustMixedStep s ready a
    obtain ⟨log,u,run,fresh,all⟩ := ih t h
    refine ⟨_,u,.cons step run,fresh,?_⟩
    intro v mem
    rcases List.mem_cons.mp mem with rfl|tail
    · exact h
    · exact all v tail

theorem readFromPin {s t : Ledger diff} (safe : ReaderSafe s t) (edits : List ByteFault)
    (pin : pinRead t.now (overwrite t.now.image.base.bytes edits)) :
    diskRead s.now.world.round.head t.now edits := by
  obtain ⟨g,v,len,size,slots,policy,sz,io,actual,voted,read⟩ := pin
  refine ⟨g,v,len,size,slots,policy,sz,io,actual,voted,?_⟩
  intro tails listing perm ghost other
  rw [singleRead _ _ _ _ _ ((fromPrior safe).2.2 tails listing perm).1,Function.update_self]
  unfold damagedBase
  rw [read ghost]
  simp

theorem simultaneous {s : Backed diff} {t : Ledger diff} (ready : robust s)
    (safe : ReaderSafe (pinCurrent s) t) (fresh : robust t.now)
    (edits : List ByteFault) (prior : distinctBudget s edits) (current : distinctBudget t.now edits)
    (k : Nat) :
    pinRead s (overwrite t.now.image.base.bytes (edits.take k)) ∧
    diskRead s.world.round.head t.now (edits.take k) := by
  have agree : Agrees s.image t.now.image.base.bytes :=
    safe.2.2.1 ⟨diff,s⟩ List.mem_cons_self
  exact ⟨damagedPin ready.1 agree _ (prefixBudget (distinctEnough ready.2 prior) k),
    readFromPin safe _ (damagedPin fresh.1 (fun _ _ => rfl) _
      (prefixBudget (distinctEnough fresh.2 current) k))⟩

theorem mixedDamage (s : Backed diff) (ready : robust s) (actions : List (MixedAction diff)) :
    ∃ log t, MixedRun (pinCurrent s) actions log t ∧ ReaderSafe (pinCurrent s) t ∧
      ∀ u ∈ t::log, ∀ edits, distinctBudget s edits → distinctBudget u.now edits → ∀ k,
        pinRead s (overwrite u.now.image.base.bytes (edits.take k)) ∧
        diskRead s.world.round.head u.now (edits.take k) := by
  obtain ⟨log,t,run,final,all⟩ := robustMixedRun (pinCurrent s) ready actions
  obtain ⟨safe,_,each⟩ := interleavedCTL run
  refine ⟨log,t,run,safe,?_⟩
  intro u mem
  rcases List.mem_cons.mp mem with rfl|tail
  · exact simultaneous ready safe final
  · exact simultaneous ready (each u tail).1 (all u tail)

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
