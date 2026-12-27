import ReplicaComputedLoads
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

def emitGate (d : Storage) (head : Word) (p : PriorImage) (os : List Word)
    (edits : List DiskEdit) (device : replica.Barrier → Bool) : replica.Barrier → Bool
  | .Stage => device .Stage && match
      sequenceEdits (guardedStep d head p os) [] edits with
    | (.Ok (),_) => true
    | _ => false
  | op => device op

theorem visibleStage {x g : Gen} {pre body limit good five result state tag kept}
    (device : replica.Barrier → Bool)
    (cb : replica.publish (fileCallbacks x (checkedStage pre body limit device) good)
      ((g,false),none) five = ok (result,state,tag))
    (visible : firstVisible kept result = true) : device .Stage = true := by
  have run := (barrierCacheRun (callbackSpec cb).1).1
  cases h : device .Stage with
  | true => rfl
  | false =>
    simp [replica.publish,barriers,checkedStage,h] at run
    simp [← run,firstVisible] at visible

theorem emittedParts {live} (d : Storage) (b : Blocks live d.five) (initial : Nat → Item)
    (head : Word) (p : PriorImage) (os : List Word) (edits : List DiskEdit)
    (device : replica.Barrier → Bool)
    (passed : emitGate d head p os edits device .Stage = true) :
    ∃ final, PartSteps b.toPartPaths d head p os 0 edits (beginStage initial) final ∧
      PrivateRun live initial final := by
  simp only [emitGate,Bool.and_eq_true] at passed
  have okGate := passed.2
  split at okGate
  next rows exec =>
    obtain ⟨parts,_,pref⟩ := extractedPrefix d head p os [] edits (by rw [emitEdits,exec] : replica.emit_edits source (editSink (guardedStep d head p os)) edits [] = ok (.Ok (),rows))
    obtain ⟨final,steps,run,_⟩ := stagePrefix b.toPartPaths d head p os
      (PrivateRun.start (initial := initial)) (fun _ _ _ => rfl) pref
    exact ⟨final,steps,run⟩
  next => contradiction

theorem emissionCuts {diff history r last}
    (past : CrashRounds diff history r last)
    (head : Word) (bytes : Buffer) (d : Storage)
    {live} (b : Blocks live d.five) (initial : Nat → Item) (success : Nat → Nat → Bool)
    (alloc : cachedNext (roundGen diff r) false = some head)
    (same : d.five = r.store.five)
    (ghost : Nat → ReplicaVote.Slots)
    (bad : List Nat) (damage : PartKey → ReplicaSize.Row) (fault : Nat → ReplicaSize.Row)
    (f : PairDigest) (body : Buffer) (attempt : Nat → ReplicaSeal.Attempt)
    (device : replica.Barrier → Bool) (inner : Payload → Option Manifest)
    (kept removed : Bool) :
    let edits := stagedEdits past ghost bytes
    let store := computeLoads d b.old initial success head (recoveredPrior past ghost)
      (r.plan.parts.map Descriptor.origin) edits
    let x : Gen := (head,store.five,if diff then .diff else .log)
    let pre := generationHeader x
    let gated := emitGate store head (recoveredPrior past ghost)
      (r.plan.parts.map Descriptor.origin) edits device
    let other := checkedStage pre.len body.len (UScalar.ofNatCore vecLimit (by unfold vecLimit; scalar_tac)) gated
    let good := fun i => completed (attempt i) pre body (Array.to_slice (sealBytes f pre body))
    let publish := replica.publish (fileCallbacks x other good) ((roundGen diff r,false),none) store.five
    (∀ result state tag, publish = ok (result,state,tag) → firstVisible kept result = true →
      bytes.val.length ≤ vecLimit ∧
      inner (raw body.val) = some (writtenPlan store bytes
        (originsAt head (recoveredPrior past ghost) (r.plan.parts.map Descriptor.origin) 0 edits) edits) ∧
      (∀ final,
        PartSteps b.toPartPaths store head (recoveredPrior past ghost)
          (r.plan.parts.map Descriptor.origin) 0 edits (beginStage initial) final → PrivateRun live initial final →
        (∀ i, i < edits.length →
          2 * ((blockRow store.five final.names b.name i).map
            (fun j => bad.contains j)).count true < (width store.five).val)) ∧
        2 * ((List.range (width store.five).val).map
          (fun j => bad.contains (b.floor + 5*edits.length+j))).count true < (width store.five).val) →
    ∃ result tag next, publish = ok (result,cacheAfter (roundGen diff r) x result,tag) ∧
      tagOutcome tag = result ∧
      CrashRounds diff (cacheCut history r.head.val x kept removed result).2 next
        (acknowledged last x result) ∧
      acknowledged last x result ≤ next.head.val ∧
      next.bytes = (if firstVisible kept result then bytes else r.bytes) ∧
      (if firstVisible kept result then CompletedRound diff r next else next = r) ∧
      ∀ slots, readNamedFull next.files slots next.vote next.head diff next.store =
        ok (some (raw next.bytes.val)) := by
  intro edits store x pre gated other good publish evidence
  apply computedCuts past head bytes d b (beginStage initial) success alloc same ghost bad
    damage fault f body attempt gated inner kept removed
  intro result state tag run visible
  obtain ⟨limit,checked,budget,mb⟩ := evidence result state tag run visible
  have passed := visibleStage gated run visible
  obtain ⟨final,steps,privateRun⟩ := emittedParts store b initial head
    (recoveredPrior past ghost) (r.plan.parts.map Descriptor.origin) edits device passed
  exact ⟨limit,checked,final,steps,budget final steps privateRun,mb⟩

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
