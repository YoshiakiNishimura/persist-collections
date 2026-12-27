import ReplicaWholeStep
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

def SafeOpen (xs : List Gen) (disk : DiskBytes) (base : Nat) (five : Bool)
    (f : PairDigest) (w : MigrationCTL.Window) (p : MigrationCTL.Phase) (side : Side)
    (last : Version PersistCollections.State) (attrs : Side → Payload)
    (decode : Data → Option Replication.Bundle) :=
  ∀ (tails : List String) (es : List RawEntry), es.Perm (baseline xs tails) →
    ∀ later : Observation disk base five,
    let v := MigrationCTL.version w side
    decodeWhole es later.rows f decode v.number = ok (some (attrs side,v)) ∧
    v.value.Valid ∧ Above v last ∧ AG engine (w,p,recovered side) (guarantee engine last)

theorem wholeStepCTL {n xs g d oldBase f header payload}
    (head : WholeHead n xs g d oldBase f header payload)
    (o : Observation d oldBase g.2.1) (tails : List String)
    {es : List RawEntry} (order : es.Perm (baseline xs tails))
    {x pre} (planned : planAfterOpen es o.rows f .whole = ok (some (x,pre)))
    {body a attempt base other r disk}
    (enc : replica.seal_trailer pairAdapter f pre body = ok a)
    (run : replica.publish (diskPublisher pre body (Array.to_slice a) attempt base other)
      d x.2.1 = ok (r,disk)) (t : Lifetimes) (new : Nat)
    {c q w last} (h : History c q (w,bootPhase r,running) last)
    (attrs : Side → Payload) (decode : Data → Option Replication.Bundle)
    (src : decode (raw payload.val) = some (bundle w n attrs .source))
    (dst : decode (raw body.val) = some (bundle w n attrs .target)) :
    ∃ good s, replica.publish (jointRecorder other good t new) (none,[none]) x.2.1 = ok (r,s) ∧
    ∀ parent ∈ s.2, ∀ removed,
      let kept := decide (parent = some new)
      let cut := cacheCut xs n x kept removed r
      (kept = true → cut.1 = n+1 ∧ WholeHead cut.1 cut.2 x disk base f pre body ∧
        SafeOpen cut.2 disk base x.2.1 f w (bootPhase r) .target last attrs decode) ∧
      (kept = false → cut.1 = n ∧ WholeHead cut.1 cut.2 g disk oldBase f header payload ∧
        SafeOpen cut.2 disk oldBase g.2.1 f w (bootPhase r) .source last attrs decode) := by
  obtain ⟨good,s,pub,choice⟩ := recordedParent run t new
  refine ⟨good,s,pub,?_⟩
  intro parent mem removed kept cut
  have visible : firstVisible kept r = kept := (choice parent mem).1
  have phase : Replication.visible (bootPhase r) kept = kept := by cases r <;> exact visible
  have step := wholeStep head o tails order planned enc run kept removed visible
  have fresh := (wholePlanSuccess head o tails order planned).2.1
  constructor
  · intro yes
    have next := step.1 yes
    refine ⟨next.number.symm.trans fresh,next,?_⟩
    intro names entries listing later
    have side : chosen (bootPhase r) kept = .target := by rw [chosen,phase,ite_eq_left yes]
    have safe := selectedWholeCTLAt n h kept (next.opened later names listing) attrs decode
      (by rw [side]; exact dst) (by rw [side]; simp [bundle,fresh])
    rw [side] at safe
    exact safe
  · intro no
    have prev := step.2 no
    refine ⟨prev.number.symm.trans head.number,prev,?_⟩
    intro names entries listing later
    have side : chosen (bootPhase r) kept = .source := by rw [chosen,phase,no]; rfl
    have safe := selectedWholeCTLAt n h kept (prev.opened later names listing) attrs decode
      (by rw [side]; exact src) (by rw [side]; simp [bundle,head.number])
    rw [side] at safe
    exact safe

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
