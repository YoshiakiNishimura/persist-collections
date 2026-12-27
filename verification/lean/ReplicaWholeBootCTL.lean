import ReplicaWholeBoot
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

def bootPhase : replica.Outcome → MigrationCTL.Phase
  | .Published => .cleanup
  | .Uncertain => .switching
  | .Rejected => .pinned

def decodeWhole (es : List RawEntry) (rows : List ReplicaSize.Row) (f : PairDigest)
    (decode : Data → Option Replication.Bundle) (rev : Nat) :
    Result (Option (Data × Version PersistCollections.State)) := do
  let opened ← openWhole es rows f
  match opened with
  | none => ok none
  | some (g,bytes) => ok (decoded decode g.1.val rev (some bytes))

theorem wholeBootCTL {c q w last r}
    (h : History c q (w,bootPhase r,running) last) (accepted : r ≠ .Rejected)
    {es five rows f pre body}
    (present : BootPresent es (firstGen five .whole))
    (named : raw pre.val = ReplicaName.name (firstGen five .whole))
    (vote : EnvelopeRead five rows f pre body)
    (attrs : Side → Payload) (decode : Data → Option Replication.Bundle)
    (codec : decode (raw body.val) = some (bundle w 0 attrs .target)) :
    let v := MigrationCTL.version w .target
    decodeWhole es rows f decode v.number = ok (some (attrs .target,v)) ∧
    CacheHistory 1 [firstGen five .whole] (firstGen five .whole) false ∧
    v.value.Valid ∧ Above v last ∧
    AG engine (w,bootPhase r,recovered .target) (guarantee engine last) := by
  intro v
  obtain ⟨opened,cache⟩ := openWholeBoot present named vote
  have side : chosen (bootPhase r) true = .target := by
    cases r <;> simp_all [bootPhase,chosen,Replication.visible]
  have allowed := Replication.allowed (bootPhase r) true
  have safety := restartSafety h true
  rw [side] at allowed safety
  have good := StrategyWrites.bridge engine (erase h) .target allowed
  have media : MigrationCTL.decode (bundle w 0 attrs .target).media = some v.value := good.2.1.1
  refine ⟨?_,cache,good.2.1.2.1,safety.1,safety.2⟩
  have number : (bundle w 0 attrs .target).generation = (firstGen five .whole).1.val := by simp [bundle,firstGen]
  simp [decodeWhole,opened,decoded,codec,number,media]
  rfl

theorem createdDiskCTL {c q w last r}
    (h : History c q (w,bootPhase r,running) last)
    {pre body a attempt base five disk f other limit}
    (named : raw pre.val = ReplicaName.name (firstGen five .whole))
    (enc : replica.seal_trailer pairAdapter f pre body = ok a)
    (run : replica.publish (diskPublisher pre body (Array.to_slice a) attempt base
      (checkedStage pre.len body.len limit other)) freshStage five = ok (r,disk))
    (accepted : r ≠ .Rejected)
    (junk : Nat → Item) (fault : Nat → ReplicaSize.Row)
    (tails : List String) {es : List RawEntry}
    (order : es.Perm (baseline [firstGen five .whole] tails))
    (attrs : Side → Payload) (decode : Data → Option Replication.Bundle)
    (codec : decode (raw body.val) = some (bundle w 0 attrs .target)) :
    let v := MigrationCTL.version w .target
    decodeWhole es (bootRows disk base five junk fault) f decode v.number =
      ok (some (attrs .target,v)) ∧
    CacheHistory 1 [firstGen five .whole] (firstGen five .whole) false ∧
    v.value.Valid ∧ Above v last ∧
    AG engine (w,bootPhase r,recovered .target) (guarantee engine last) := by
  have vote := (bootAlternatives .whole named enc run accepted junk fault tails).1.2.2
  have present : BootPresent es (firstGen five .whole) :=
    ⟨firstRetry five .whole true tails order,firstScan five .whole true tails order⟩
  exact wholeBootCTL h accepted present named vote attrs decode codec

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
