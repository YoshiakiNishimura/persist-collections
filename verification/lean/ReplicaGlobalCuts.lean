import ReplicaEmitGate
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

theorem distinctRows {live} {d : Storage} {b : Blocks live d.five} {fresh p os n xs s u initial}
    (steps : PartSteps b.toPartPaths d fresh p os n xs s u)
    (stable : ∀ k, k < b.floor → s.bytes k = initial k)
    (reads : InitialReads (d := d) b initial fresh p os n xs) :
    ∀ i, n ≤ i → i < n + xs.length → (blockRow d.five u.names b.name i).Nodup := by
  induction steps with
  | nil => simp; intros; omega
  | @cons n x xs s t u hn hx one rest ih =>
    rw [InitialReads] at reads
    intro i lo hi
    simp only [List.length_cons] at hi
    by_cases eq : i = n
    · subst i
      let fs : Inodes := ⟨[],u.bytes,u.bytes,fun _ _ => rfl⟩
      obtain ⟨hist,_,_⟩ := blockPlacement one rest (fs := fs) rfl (by
        intro j hj linked
        rw [stable _ (b.below n j hj)]
        exact reads.1 hn hx j hj linked)
      let ids := (b.alloc n).names (d.attempts n) (partFrame fresh p os n x hn hx)
      have row : blockRow d.five u.names b.name n = (List.range (width d.five).val).map ids := by
        apply List.map_congr_left
        intro j hj
        unfold slotId
        rw [blockTarget one rest j (List.mem_range.mp hj)]
        rfl
      rw [row]
      exact List.Nodup.map_on (fun i hi j hj =>
        linkUnique hist i j (List.mem_range.mp hi) (List.mem_range.mp hj)) List.nodup_range
    · apply ih _ reads.2 i (by omega) (by omega)
      intro k hk
      rw [freshOutside one (k := k) (fun j _ _ => by
        change k ≠ b.fresh n j
        rw [b.offsets]
        change k ≠ b.floor + 5*n + j
        omega)]
      exact stable k hk

theorem globalCuts {diff history r last}
    (past : CrashRounds diff history r last)
    (head : Word) (bytes : Buffer) (d : Storage)
    {live} (b : Blocks live d.five) (initial : Nat → Item) (success : Nat → Nat → Bool)
    (alloc : cachedNext (roundGen diff r) false = some head)
    (same : d.five = r.store.five)
    (ghost : Nat → ReplicaVote.Slots)
    (bad : List Nat) (minority : 2 * bad.length < (width d.five).val) (damage : PartKey → ReplicaSize.Row) (fault : Nat → ReplicaSize.Row)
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
        (originsAt head (recoveredPrior past ghost) (r.plan.parts.map Descriptor.origin) 0 edits) edits)) →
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
  apply emissionCuts past head bytes d b initial success alloc same ghost bad damage fault f body
    attempt device inner kept removed
  intro result state tag run visible
  obtain ⟨limit,checked⟩ := evidence result state tag run visible
  let fs : Inodes := ⟨bad,initial,initial,fun _ _ => rfl⟩
  have bound (row : List Nat) (distinct : row.Nodup) :
      2 * (row.map (fun j => bad.contains j)).count true < (width store.five).val :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (inodeBound fs row distinct)) minority
  refine ⟨limit,checked,?_,?_⟩
  · intro final steps _ i hi
    apply bound
    exact distinctRows steps (fun _ _ => rfl)
      (computedReads d b initial success head (recoveredPrior past ghost)
        (r.plan.parts.map Descriptor.origin) edits) i (Nat.zero_le _) (by simpa using hi)
  · let ids := fun j => b.floor + 5*edits.length + j
    have unique : ((List.range (width store.five).val).map ids).Nodup :=
      List.Nodup.map_on (fun i _ j _ => Nat.add_left_cancel) List.nodup_range
    simpa only [List.map_map,Function.comp_def,ids] using bound _ unique

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
