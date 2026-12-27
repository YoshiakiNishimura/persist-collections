import ReplicaPublicationFrame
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

-- Only the new name starts absent. The old generation has its own binding.
theorem recordedParent {pre body trailer attempt base other start five r disk}
    (run : replica.publish (diskPublisher pre body trailer attempt base other) start five =
      ok (r,disk)) (t : Lifetimes) (new : Nat) :
    ∃ good s, replica.publish (jointRecorder other good t new) (none,[none]) five = ok (r,s) ∧
      ∀ parent ∈ s.2, firstVisible (decide (parent = some new)) r = decide (parent = some new) ∧
        (parent = none ∨ parent = some new) := by
  obtain ⟨_,good,plain⟩ := actualBarriers run
  have obtainRun : ∃ s, replica.publish (jointRecorder other good t new) (none,[none]) five =
      ok (r,s) := by
    by_cases reject : r = .Rejected
    · subst r
      obtain ⟨saved,pub⟩ := rejectedRecorder plain t new
      exact ⟨_,pub⟩
    · exact ⟨_,replayAccepted plain reject t new⟩
  obtain ⟨⟨saved,parents⟩,pub⟩ := obtainRun
  refine ⟨good,_,pub,?_⟩
  intro parent mem
  change parent ∈ parents at mem
  rw [(jointProjection pub).2.1] at mem
  cases r <;> simp [firstVisible,parentChoices] at mem ⊢ <;> grind

theorem secondFallback {es five f header payload oldBase junk fault}
    {oldTrailer oldAttempt before start}
    (older : DiskSequence header payload oldTrailer oldAttempt oldBase before (width five).val start)
    (present : BootPresent es (firstGen five .whole))
    (named : raw header.val = ReplicaName.name (firstGen five .whole))
    (vote : EnvelopeRead five (bootRows start oldBase five junk fault) f header payload)
    (kind : UnitKind) {x pre}
    (planned : planAfterOpen es (bootRows start oldBase five junk fault) f kind = ok (some (x,pre)))
    {body a attempt base other r disk}
    (enc : replica.seal_trailer pairAdapter f pre body = ok a)
    (run : replica.publish (diskPublisher pre body (Array.to_slice a) attempt base other)
      start x.2.1 = ok (r,disk)) (t : Lifetimes) (new : Nat) :
    ∃ good s, replica.publish (jointRecorder other good t new) (none,[none]) x.2.1 = ok (r,s) ∧
    ∀ parent ∈ s.2, ∀ (removed : Bool) (tails : List String) (after : List RawEntry),
      let kept := decide (parent = some new)
      let g := firstGen five .whole
      let cut := cacheCut [g] 1 x kept removed r
      after.Perm (baseline cut.2 tails) →
        CacheHistory cut.1 cut.2 (if kept then x else g) false ∧
        cachedNext (if kept then x else g) false = some (if kept then 3#u64 else 2#u64) ∧
        (parent = none →
          openWhole after (bootRows disk oldBase five junk fault) f = ok (some (g,raw payload.val))) := by
  obtain ⟨good,s,pub,choice⟩ := recordedParent run t new
  refine ⟨good,s,pub,?_⟩
  intro parent mem removed tails after kept g cut order
  obtain ⟨hist,scan,_,next⟩ := secondReopen present named vote kind planned enc run kept removed tails order
  have visible : firstVisible kept r = kept := (choice parent mem).1
  simp only [selectedHead,visible] at hist scan next
  refine ⟨hist,next,?_⟩
  intro lost
  have absent : kept = false := by simp [kept,lost]
  simp [absent] at scan
  have opened : BootPresent after g := ⟨by simp [createPermitted,scan],scan⟩
  exact (openWholeBoot opened named (preserveOlderVote run older vote)).1

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
