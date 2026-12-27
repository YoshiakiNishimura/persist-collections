import ReplicaSecondFallback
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

structure Observation (disk : DiskBytes) (base : Nat) (five : Bool) where
  fs : Inodes
  fault : Nat → ReplicaSize.Row
  healthy : ∀ i, i < (width five).val → base+i ∉ fs.bad →
    (fs.stored (base+i)).map (fun v => v.val) = disk (base+i)
  budget : 2 * localFaults fs base five < (width five).val

def Observation.rows {disk base five} (o : Observation disk base five) :=
  manifestRows o.fs base five o.fault

theorem observedSequence {pre body a attempt base before disk f n xs}
    (live : Live n xs) (g : Gen) (mem : g ∈ xs)
    (named : raw pre.val = ReplicaName.name g)
    (enc : replica.seal_trailer pairAdapter f pre body = ok a)
    (seq : DiskSequence pre body (Array.to_slice a) attempt base before (width g.2.1).val disk)
    {after} (frame : PreservesOccupied disk after) (o : Observation after base g.2.1) :
    EnvelopeRead g.2.1 o.rows f pre body := by
  let writes := fun i => output (attempt i) pre body (Array.to_slice a)
  have healthy : ∀ i, 0 ≤ i → i < 0+(width g.2.1).val → base+i ∉ o.fs.bad →
      (o.fs.stored (base+i)).map (fun v => v.val) = some (writes i) := by
    intro i _ hi good
    have lt : i < (width g.2.1).val := by omega
    have content := priorBytes seq i lt
    rw [o.healthy i lt good,frame _ (by rw [content];simp),content]
    exact congrArg some (successfulBytes ((sequenceStore seq).2.1 i lt)).symm
  have bound := localCount writes o.fs base o.fault 0 (width g.2.1).val healthy
  rw [← List.range_eq_range'] at bound
  have len : o.rows.length = (width g.2.1).val := by simp [Observation.rows,manifestRows]
  refine sequenceVote live g mem named enc seq o.rows len ?_
  rw [len]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 bound) o.budget

theorem changingFallback {es five f header payload oldBase oldAttempt before start oldA oldOther oldResult}
    (firstEnc : replica.seal_trailer pairAdapter f header payload = ok oldA)
    (first : replica.publish (diskPublisher header payload (Array.to_slice oldA) oldAttempt
      oldBase oldOther) before five = ok (oldResult,start))
    (accepted : oldResult ≠ .Rejected) (initial : Observation start oldBase five)
    (present : BootPresent es (firstGen five .whole))
    (named : raw header.val = ReplicaName.name (firstGen five .whole))
    (kind : UnitKind) {x pre}
    (planned : planAfterOpen es initial.rows f kind = ok (some (x,pre)))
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
        (parent = none → ∀ later : Observation disk oldBase five,
          openWhole after later.rows f = ok (some (g,raw payload.val))) := by
  have older := (publishSequence first accepted).1
  have live := (cacheInvariant (firstCache five .whole)).1
  have vote := observedSequence live (firstGen five .whole) (by simp) named firstEnc older
    (fun _ _ => rfl) initial
  obtain ⟨good,s,pub,choice⟩ := recordedParent run t new
  refine ⟨good,s,pub,?_⟩
  intro parent mem removed tails after kept g cut order
  obtain ⟨hist,scan,_,next⟩ := secondReopen present named vote kind planned enc run kept removed tails order
  have visible : firstVisible kept r = kept := (choice parent mem).1
  simp only [selectedHead,visible] at hist scan next
  refine ⟨hist,next,?_⟩
  intro lost later
  have absent : kept = false := by simp [kept,lost]
  simp [absent] at scan
  have opened : BootPresent after g := ⟨by simp [createPermitted,scan],scan⟩
  exact (openWholeBoot opened named (observedSequence live (firstGen five .whole)
    (by simp) named firstEnc older (publicationFrame run) later)).1

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
