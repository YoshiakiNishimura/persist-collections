import ReplicaEmittedPlan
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

def encodedRows (encode : Manifest → Option Buffer) (d : Storage) (bytes : Buffer)
    (head : Word) (p : PriorImage) (os : List Word) (xs : List DiskEdit) : Option Buffer :=
  match sequenceEdits (guardedStep d head p os) [] xs with
  | (.Ok (),rows) => encode (emittedPlan d bytes rows xs)
  | _ => none

theorem failedEncoding {d head p os xs rows} (encode : Manifest → Option Buffer) (bytes : Buffer)
    (run : replica.emit_edits source (editSink (guardedStep d head p os)) xs [] =
      ok (.Err (),rows)) :
    encodedRows encode d bytes head p os xs = none := by
  rw [emitEdits,Result.ok.injEq] at run
  simp [encodedRows,run]

def codecGate (encoded : Option Buffer) (device : replica.Barrier → Bool) : replica.Barrier → Bool
  | .Stage => device .Stage && encoded.isSome
  | op => device op

theorem acceptedEncoding {d bytes head p os xs device encode}
    (inner : Payload → Option Manifest)
    (codec : ∀ m (buf : Buffer), encode m = some buf → inner (raw buf.val) = some m)
    (passed : emitGate d head p os xs
      (codecGate (encodedRows encode d bytes head p os xs) device) .Stage = true) :
    let encoded := encodedRows encode d bytes head p os xs
    ∃ buf, encoded = some buf ∧
      inner (raw buf.val) = some (writtenPlan d bytes (originsAt head p os 0 xs) xs) := by
  simp only [emitGate,codecGate,Bool.and_eq_true] at passed
  have present := passed.1.2
  intro encoded
  obtain ⟨buf,eq⟩ := Option.isSome_iff_exists.mp present
  refine ⟨buf,eq,?_⟩
  unfold encodedRows at eq
  split at eq
  next rows exec =>
    have run : replica.emit_edits source (editSink (guardedStep d head p os)) xs [] =
        ok (.Ok (),rows) := by rw [emitEdits,exec]
    rw [← (emittedPlanEq bytes run).2]
    exact codec _ _ eq
  next => contradiction

theorem codecCuts {diff history r last}
    (past : CrashRounds diff history r last)
    (head : Word) (bytes : Buffer) (d : Storage)
    {live} (b : Blocks live d.five) (initial : Nat → Item) (success : Nat → Nat → Bool)
    (alloc : cachedNext (roundGen diff r) false = some head)
    (same : d.five = r.store.five)
    (ghost : Nat → ReplicaVote.Slots)
    (bad : List Nat) (minority : 2 * bad.length < (width d.five).val) (damage : PartKey → ReplicaSize.Row) (fault : Nat → ReplicaSize.Row)
    (f : PairDigest) (encode : Manifest → Option Buffer) (attempt : Nat → ReplicaSeal.Attempt)
    (device : replica.Barrier → Bool) (inner : Payload → Option Manifest)
    (codec : ∀ m (buf : Buffer), encode m = some buf → inner (raw buf.val) = some m)
    (limit : bytes.val.length ≤ vecLimit)
    (kept removed : Bool) :
    let edits := stagedEdits past ghost bytes
    let store := computeLoads d b.old initial success head (recoveredPrior past ghost)
      (r.plan.parts.map Descriptor.origin) edits
    let x : Gen := (head,store.five,if diff then .diff else .log)
    let pre := generationHeader x
    let encoded := encodedRows encode store bytes head (recoveredPrior past ghost)
      (r.plan.parts.map Descriptor.origin) edits
    let body := encoded.getD bytes
    let gate := codecGate encoded device
    let gated := emitGate store head (recoveredPrior past ghost)
      (r.plan.parts.map Descriptor.origin) edits gate
    let other := checkedStage pre.len body.len (UScalar.ofNatCore vecLimit (by unfold vecLimit; scalar_tac)) gated
    let good := fun i => completed (attempt i) pre body (Array.to_slice (sealBytes f pre body))
    let publish := replica.publish (fileCallbacks x other good) ((roundGen diff r,false),none) store.five
    ∃ result tag next, publish = ok (result,cacheAfter (roundGen diff r) x result,tag) ∧
      tagOutcome tag = result ∧
      (encoded = none → result = .Rejected) ∧
      CrashRounds diff (cacheCut history r.head.val x kept removed result).2 next
        (acknowledged last x result) ∧
      acknowledged last x result ≤ next.head.val ∧
      next.bytes = (if firstVisible kept result then bytes else r.bytes) ∧
      (if firstVisible kept result then CompletedRound diff r next else next = r) ∧
      ∀ slots, readNamedFull next.files slots next.vote next.head diff next.store =
        ok (some (raw next.bytes.val)) := by
  intro edits store x pre encoded body gate gated other good publish
  have evidence : ∀ result state tag, publish = ok (result,state,tag) → firstVisible kept result = true →
      bytes.val.length ≤ vecLimit ∧ inner (raw body.val) = some (writtenPlan store bytes
        (originsAt head (recoveredPrior past ghost) (r.plan.parts.map Descriptor.origin) 0 edits) edits) := by
    intro result state tag cb visible
    obtain ⟨buf,eq,checked⟩ := acceptedEncoding inner codec (visibleStage gated cb visible)
    have sameBody : body = buf := by change encoded = some buf at eq; simp [body,eq]
    exact ⟨limit,by rw [sameBody]; exact checked⟩
  obtain ⟨result,tag,next,cb,err,rest⟩ := globalCuts past head bytes d b initial success alloc
    same ghost bad minority damage fault f body attempt gate inner kept removed evidence
  refine ⟨result,tag,next,cb,err,?_,rest⟩
  intro missing
  change publish = ok (result,cacheAfter (roundGen diff r) x result,tag) at cb
  have run := (barrierCacheRun (callbackSpec cb).1).1
  have stop : gated .Stage = false := by simp [gated,emitGate,gate,codecGate,missing]
  simp [replica.publish,barriers,other,checkedStage,stop] at run
  exact run.symm

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
