import ReplicaBootstrap
import ReplicaDiskCallbacks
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
theorem allCuts {diff history r last}
    (past : CrashRounds diff history r last)
    (head : Word) (bytes : Buffer) (store : Storage)
    (alloc : cachedNext (roundGen diff r) false = some head)
    (same : store.five = r.store.five)
    (ghost : Nat → ReplicaVote.Slots)
    (bad : List Nat) (damage : PartKey → ReplicaSize.Row) (fault : Nat → ReplicaSize.Row)
    (f : PairDigest) (body : Buffer) (attempt : Nat → ReplicaSeal.Attempt)
    (device : replica.Barrier → Bool) (inner : Payload → Option Manifest)
    (kept removed : Bool) :
    let x : Gen := (head,store.five,if diff then .diff else .log)
    let pre := generationHeader x
    let other := checkedStage pre.len body.len (UScalar.ofNatCore vecLimit (by unfold vecLimit; scalar_tac)) device
    let good := fun i => completed (attempt i) pre body (Array.to_slice (sealBytes f pre body))
    let publish := replica.publish (fileCallbacks x other good) ((roundGen diff r,false),none) store.five
    let edits := stagedEdits past ghost bytes
    (∀ result state tag, publish = ok (result,state,tag) → firstVisible kept result = true →
      bytes.val.length ≤ vecLimit ∧
      inner (raw body.val) = some (writtenPlan store bytes
        (originsAt head (recoveredPrior past ghost) (r.plan.parts.map Descriptor.origin) 0 edits) edits) ∧
      ∃ (live : Nat → Prop) (b : Blocks live store.five), ∃ start final,
        PartSteps b.toPartPaths store head (recoveredPrior past ghost)
          (r.plan.parts.map Descriptor.origin) 0 edits start final ∧
        InitialReads (d := store) b start.bytes head (recoveredPrior past ghost)
          (r.plan.parts.map Descriptor.origin) 0 edits ∧
        (∀ i, i < edits.length →
          2 * ((blockRow store.five final.names b.name i).map
            (fun j => bad.contains j)).count true < (width store.five).val) ∧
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
  intro x pre other good publish edits evidence
  obtain ⟨result,state,tag,cb⟩ := callbackTotal (roundGen diff r) x other good store.five
  obtain ⟨cached,err⟩ := callbackSpec cb
  obtain ⟨plain,eq⟩ := barrierCacheRun cached
  subst state
  cases visible : firstVisible kept result with
  | false =>
    rw [same] at cached
    have reboot := CrashRounds.reboot (removed := removed) (kept := kept)
      past alloc same cached (after := r) (by rw [visible]; exact .hidden)
    have inv := crashInvariant reboot
    exact ⟨result,tag,r,cb,err,reboot,inv.2.2.2,by simp [visible],by simp [visible],
      fun slots => (historyRead inv.1 slots).1⟩
  | true =>
    obtain ⟨limit,checked,live,b,start,final,steps,reads,budget,mb⟩ := evidence _ _ _ cb visible
    obtain ⟨next,bytesEq,_,_,_,_,done,reboot,bound,full,_⟩ :=
      bootstrap past head bytes store alloc same ghost limit (b := b) steps reads bad damage fault
        budget mb f body attempt device result inner checked plain kept removed visible
    exact ⟨result,tag,next,cb,err,reboot,bound,by simpa [visible] using bytesEq,
      by simpa [visible] using done,fun slots => by rw [bytesEq]; exact full slots⟩

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
