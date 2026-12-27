import ReplicaChangingFaults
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

theorem selectedWholeRead {g : Gen} (whole : g.2.2 = .whole)
    {es rows f pre body} (scan : replica.try_newest decimalProducer ⟨es,none,∅⟩ = ok (.Ok (some g)))
    (named : raw pre.val = ReplicaName.name g)
    (vote : EnvelopeRead g.2.1 rows f pre body) :
    openWhole es rows f = ok (some (g,raw body.val)) := by
  have header : typedBlock (ReplicaName.name g) = some pre := by rw [← named,blockInverse]
  simp [openWhole,scan,whole,header,envelopeExecution vote]

theorem selectedWholeCTLAt (n : Nat) {c q w last p}
    (h : History c q (w,p,running) last) (kept : Bool)
    {es rows f g bytes} (opened : openWhole es rows f = ok (some (g,bytes)))
    (attrs : Side → Payload) (decode : Data → Option Replication.Bundle)
    (codec : decode bytes = some (bundle w n attrs (chosen p kept)))
    (number : (bundle w n attrs (chosen p kept)).generation = g.1.val) :
    let side := chosen p kept
    let v := MigrationCTL.version w side
    decodeWhole es rows f decode v.number = ok (some (attrs side,v)) ∧
    v.value.Valid ∧ Above v last ∧ AG engine (w,p,recovered side) (guarantee engine last) := by
  intro side v
  have good := StrategyWrites.bridge engine (erase h) side (Replication.allowed p kept)
  have media : MigrationCTL.decode (bundle w n attrs side).media = some v.value := good.2.1.1
  refine ⟨?_,good.2.1.2.1,good.2.2.1,(restartSafety h kept).2⟩
  simp [decodeWhole,opened,decoded,codec,number,media,side]
  rfl

theorem selectedWholeCTL {c q w last p}
    (h : History c q (w,p,running) last) (kept : Bool)
    {es rows f g bytes} (opened : openWhole es rows f = ok (some (g,bytes)))
    (attrs : Side → Payload) (decode : Data → Option Replication.Bundle)
    (codec : decode bytes = some (bundle w 1 attrs (chosen p kept)))
    (number : (bundle w 1 attrs (chosen p kept)).generation = g.1.val) :
    let side := chosen p kept
    let v := MigrationCTL.version w side
    decodeWhole es rows f decode v.number = ok (some (attrs side,v)) ∧
    v.value.Valid ∧ Above v last ∧ AG engine (w,p,recovered side) (guarantee engine last) := by
  exact selectedWholeCTLAt 1 h kept opened attrs decode codec number

theorem wholeSwitchCTL {es five f header payload oldBase oldAttempt before start oldA oldOther oldResult}
    (firstEnc : replica.seal_trailer pairAdapter f header payload = ok oldA)
    (first : replica.publish (diskPublisher header payload (Array.to_slice oldA) oldAttempt
      oldBase oldOther) before five = ok (oldResult,start))
    (accepted : oldResult ≠ .Rejected) (initial : Observation start oldBase five)
    (present : BootPresent es (firstGen five .whole))
    (named : raw header.val = ReplicaName.name (firstGen five .whole))
    {x pre}
    (planned : planAfterOpen es initial.rows f .whole = ok (some (x,pre)))
    {body a attempt base other r disk}
    (enc : replica.seal_trailer pairAdapter f pre body = ok a)
    (run : replica.publish (diskPublisher pre body (Array.to_slice a) attempt base other)
      start x.2.1 = ok (r,disk)) (t : Lifetimes) (new : Nat)
    {c q w last} (h : History c q (w,bootPhase r,running) last)
    (attrs : Side → Payload) (decode : Data → Option Replication.Bundle)
    (src : decode (raw payload.val) = some (bundle w 1 attrs .source))
    (dst : decode (raw body.val) = some (bundle w 1 attrs .target)) :
    ∃ good s, replica.publish (jointRecorder other good t new) (none,[none]) x.2.1 = ok (r,s) ∧
    ∀ parent ∈ s.2, ∀ (removed : Bool) (tails : List String) (after : List RawEntry),
      let kept := decide (parent = some new)
      let g := firstGen five .whole
      let cut := cacheCut [g] 1 x kept removed r
      after.Perm (baseline cut.2 tails) →
      ∀ later : Observation disk (if kept then base else oldBase) five,
        let side := chosen (bootPhase r) kept
        let v := MigrationCTL.version w side
        decodeWhole after later.rows f decode v.number = ok (some (attrs side,v)) ∧
        v.value.Valid ∧ Above v last ∧
        AG engine (w,bootPhase r,recovered side) (guarantee engine last) := by
  have older := (publishSequence first accepted).1
  have live := (cacheInvariant (firstCache five .whole)).1
  have vote := observedSequence live (firstGen five .whole) (by simp) named firstEnc older
    (fun _ _ => rfl) initial
  obtain ⟨p,plan,bytes,_⟩ := planSecond present named vote .whole
  have same := planned.symm.trans plan
  rw [Result.ok.injEq,Option.some.injEq,Prod.mk.injEq] at same
  obtain ⟨rfl,rfl⟩ := same
  obtain ⟨good,s,pub,choice⟩ := recordedParent run t new
  refine ⟨good,s,pub,?_⟩
  intro parent mem removed tails after kept g cut order later
  obtain ⟨hist,scan,_⟩ := secondReopen present named vote .whole planned enc run kept removed tails order
  have visible : firstVisible kept r = kept := (choice parent mem).1
  have phase : Replication.visible (bootPhase r) kept = kept := by
    cases r <;> exact visible
  simp only [selectedHead,visible] at hist scan
  revert later
  by_cases seen : kept = true
  · have ok : r ≠ .Rejected := by rintro rfl; simp [firstVisible,seen] at visible
    rw [ite_eq_left seen] at hist scan ⊢
    intro later
    have now := (cacheInvariant hist).1
    have current := newestMember ((cacheInvariant hist).2 rfl)
    have env := observedSequence now _ current bytes enc (publishSequence run ok).1
      (fun _ _ => rfl) later
    have opened := selectedWholeRead rfl scan bytes env
    apply selectedWholeCTL h kept opened attrs decode
    · rw [chosen,phase,ite_eq_left seen]; exact dst
    · rw [chosen,phase,ite_eq_left seen]; simp [bundle,secondGen]
  · rw [ite_eq_right seen] at scan ⊢
    intro later
    have env := observedSequence live (firstGen five .whole) (by simp) named firstEnc older
      (publicationFrame run) later
    have opened := selectedWholeRead rfl scan named env
    apply selectedWholeCTL h kept opened attrs decode
    · rw [chosen,phase,ite_eq_right seen]; exact src
    · rw [chosen,phase,ite_eq_right seen]; simp [bundle,firstGen]

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
