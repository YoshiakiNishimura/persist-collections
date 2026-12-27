import ReplicaCodecCTL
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

structure Request (w : World diff) where
  bytes : Buffer
  d : Storage
  live : Nat → Prop
  blocks : Blocks live d.five
  initial : Nat → Item
  success : Nat → Nat → Bool
  policy : d.five = w.round.store.five
  ghost : Nat → ReplicaVote.Slots
  bad : List Nat
  minority : 2 * bad.length < (width d.five).val
  damage : PartKey → ReplicaSize.Row
  fault : Nat → ReplicaSize.Row
  digest : PairDigest
  encode : Manifest → Option Buffer
  attempt : Nat → ReplicaSeal.Attempt
  device : replica.Barrier → Bool
  inner : Payload → Option Manifest
  codec : ∀ m (buf : Buffer), encode m = some buf → inner (raw buf.val) = some m
  limit : bytes.val.length ≤ vecLimit
  kept : Bool
  removed : Bool

abbrev Event := Option (replica.Outcome × Option replica.Barrier)

def execution {w : World diff} (q : Request w) (head : Word) :=
  let p := recoveredPrior w.history q.ghost
  let os := w.round.plan.parts.map Descriptor.origin
  let edits := stagedEdits w.history q.ghost q.bytes
  let store := computeLoads q.d q.blocks.old q.initial q.success head p os edits
  let x : Gen := (head,store.five,if diff then .diff else .log)
  let pre := generationHeader x
  let encoded := encodedRows q.encode store q.bytes head p os edits
  let body := encoded.getD q.bytes
  let gated := emitGate store head p os edits (codecGate encoded q.device)
  let other := checkedStage pre.len body.len (UScalar.ofNatCore vecLimit (by unfold vecLimit; scalar_tac)) gated
  let good := fun i => completed (q.attempt i) pre body (Array.to_slice (sealBytes q.digest pre body))
  replica.publish (fileCallbacks x other good) ((roundGen diff w.round,false),none) store.five

def observed {w : World diff} (q : Request w) (event : Event) (u : World diff) : Prop :=
  match cachedNext (roundGen diff w.round) false, event with
  | none, none => w.round.head.val = U64.max ∧ u = w
  | some head, some (result,tag) =>
    let x : Gen := (head,q.d.five,if diff then .diff else .log)
    execution q head = ok (result,cacheAfter (roundGen diff w.round) x result,tag) ∧
    tagOutcome tag = result ∧
    u.generations = (cacheCut w.generations w.round.head.val x q.kept q.removed result).2 ∧
    u.last = acknowledged w.last x result ∧
    u.round.bytes = (if firstVisible q.kept result then q.bytes else w.round.bytes)
  | _, _ => False

theorem total {w : World diff} (q : Request w) :
    ∃ event u, observed q event u ∧ Reach (machine diff) (point w) (point u) := by
  cases alloc : cachedNext (roundGen diff w.round) false with
  | none =>
    have blocked := (cacheBlocked (crashInvariant w.history).2.1).mp alloc
    exact ⟨none,w,by simp [observed,alloc,show w.round.head.val = U64.max by simpa using blocked],.refl⟩
  | some head =>
    obtain ⟨⟨result,state,tag,run⟩,spec⟩ := publicationCTL w.history head q.bytes q.d
      q.blocks q.initial q.success alloc q.policy q.ghost q.bad q.minority q.damage q.fault
      q.digest q.encode q.attempt q.device q.inner q.codec q.limit q.kept q.removed
    obtain ⟨err,eq,_,u,gens,last,read,path,_⟩ := spec result state tag run
    subst state
    refine ⟨some (result,tag),u,?_,path⟩
    unfold observed
    rw [alloc]
    exact ⟨run,err,gens,last,read⟩

theorem eventUnique {w u v : World diff} {q : Request w} {a b}
    (left : observed q a u) (right : observed q b v) :
    a = b ∧ u.last = v.last ∧ u.generations = v.generations ∧ u.round.bytes = v.round.bytes := by
  unfold observed at left right
  cases alloc : cachedNext (roundGen diff w.round) false <;>
    rw [alloc] at left right <;> cases a <;> cases b <;> simp_all only
  · simp
  · obtain ⟨run,_,gens,last,bytes⟩ := left
    obtain ⟨run',_,gens',last',bytes'⟩ := right
    rw [Result.ok.injEq,Prod.mk.injEq,Prod.mk.injEq] at run
    grind

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
