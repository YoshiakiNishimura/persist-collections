import ReplicaReopenedCTL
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

def point {diff} (w : World diff) : Point (World diff) Unit Payload :=
  (w,(),recovered (version w).value)

theorem ackAdvance {diff history r last} (past : CrashRounds diff history r last)
    (x : Gen) (alloc : cachedNext (roundGen diff r) false = some x.1)
    (result : replica.Outcome) : last ≤ acknowledged last x result := by
  have inv := crashInvariant past
  have cache := inv.2.1
  have fresh := (nextSpec (cacheInvariant cache).1).2 x.1
    (by rw [cachedEq ((cacheInvariant cache).2 rfl),alloc])
  cases result <;> simp [acknowledged]; have := inv.2.2.2; omega

theorem publicationCTL {diff history r last}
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
    let w : World diff := ⟨history,r,last,past⟩
    (∃ result state tag, publish = ok (result,state,tag)) ∧
    ∀ result state tag, publish = ok (result,state,tag) →
      tagOutcome tag = result ∧ state = cacheAfter (roundGen diff r) x result ∧
      (encoded = none → result = .Rejected) ∧
      ∃ u : World diff, u.generations = (cacheCut history r.head.val x kept removed result).2 ∧
        u.last = acknowledged last x result ∧
        u.round.bytes = (if firstVisible kept result then bytes else r.bytes) ∧
        Reach (machine diff) (point w) (point u) ∧
        Above (version u) (version w) ∧
        AG (machine diff) (point u) (guarantee (machine diff) (version u)) := by
  intro edits store x pre encoded body gate gated other good publish w
  obtain ⟨result,tag,next,run,err,missing,hist,_,read,choice,_⟩ :=
    codecCuts past head bytes d b initial success alloc same ghost bad minority damage fault
      f encode attempt device inner codec limit kept removed
  change publish = ok (result,cacheAfter (roundGen diff r) x result,tag) at run
  refine ⟨⟨_,_,_,run⟩,?_⟩
  intro outcome state label observed
  rw [run,Result.ok.injEq] at observed
  cases observed
  let u : World diff := ⟨_,next,_,hist⟩
  have edge : next = r ∨ CompletedRound diff r next := by
    split at choice
    · exact Or.inr choice
    · exact Or.inl choice
  obtain ⟨path,above⟩ := nextRead w u (ackAdvance past x alloc result) edge
  exact ⟨err,rfl,missing,u,rfl,rfl,read,path,above,always u⟩

theorem repeatedCuts {diff} {w u : World diff}
    (trace : Relation.ReflTransGen (fun a b : World diff =>
      Reach (machine diff) (point a) (point b)) w u) :
    Reach (machine diff) (point w) (point u) ∧ w.last ≤ u.last ∧
    Above (version u) (version w) ∧
    guarantee (machine diff) (version w) (point u) := by
  have append {x y z} (first : Reach (machine diff) x y) (last : Reach (machine diff) y z) :
      Reach (machine diff) x z := by
    induction last with
    | refl => exact first
    | more _ step ih => exact .more ih step
  have path : Reach (machine diff) (point w) (point u) := by
    induction trace with
    | refl => exact .refl
    | tail _ step ih => exact append ih step
  have result := always w (point u) path
  exact ⟨path,floors path,(result.2.1 (version u).value rfl).2,result⟩

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
