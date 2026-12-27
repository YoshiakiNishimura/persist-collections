import ReplicaNamedRounds
import ReplicaReopenCut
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

def roundGen (diff : Bool) (r : NamedRound) : Gen :=
  (r.head,r.store.five,if diff then .diff else .log)

inductive CompletedRound (diff : Bool) (r : NamedRound) : NamedRound → Prop where
  | finish
    (ghost : Nat → ReplicaVote.Slots)
    {p : PriorImage} {xs : List DiskEdit} {next : NamedRound}
    (read : readNamedPrior r.files ghost r.vote r.head diff r.store = ok (some p))
    (stage : typedStage diff p.headers p.blocks p.current next.bytes = ok (some xs))
    (inc : r.head.val < next.head.val) (limit : next.bytes.val.length ≤ vecLimit)
    (policy : next.vote.five = next.store.five)
    (planEq : next.plan = writtenPlan next.store next.bytes
      (originsAt next.head p (r.plan.parts.map Descriptor.origin) 0 xs) xs)
    {live : Nat → Prop} {b : Blocks live next.store.five} {start final fs folder}
    (steps : PartSteps b.toPartPaths next.store next.head p
      (r.plan.parts.map Descriptor.origin) 0 xs start final)
    (stored : Inodes.stored fs = final.bytes)
    (reads : InitialReads (d := next.store) b start.bytes next.head p
      (r.plan.parts.map Descriptor.origin) 0 xs)
    (names : final.names = Folder.parts folder)
    (budget : ∀ i, i < xs.length →
      2 * ((blockRow next.store.five final.names b.name i).map fs.mark).count true <
        (width next.store.five).val)
    (damage : PartKey → ReplicaSize.Row)
    (filesEq : next.files = folderFiles folder b.name fs next.store.five xs.length damage) : CompletedRound diff r next

theorem extendNamed {diff r next} (past : NamedHistory diff r)
    (edge : CompletedRound diff r next) : NamedHistory diff next := by
  cases edge with
  | finish ghost read stage inc limit policy planEq steps stored reads names budget damage filesEq =>
    exact .step past ghost read stage inc limit policy planEq steps stored reads names budget damage filesEq

-- Interrupted unpublished work does not require a completed candidate.
inductive RestartChoice (diff : Bool) (r : NamedRound) (x : Gen) : Bool → NamedRound → Prop where
  | hidden : RestartChoice diff r x false r
  | shown {next} (link : roundGen diff next = x) (done : CompletedRound diff r next) :
      RestartChoice diff r x true next

def acknowledged (last : Nat) (x : Gen) : replica.Outcome → Nat
  | .Published => x.1.val
  | _ => last

inductive CrashRounds (diff : Bool) : List Gen → NamedRound → Nat → Prop where
  | initial {xs r} (start : Ready diff r)
      (cache : CacheHistory r.head.val xs (roundGen diff r) false)
      (uniform : ∀ y ∈ xs, y.2.1 = r.store.five) : CrashRounds diff xs r r.head.val
  | reboot {xs r last x other good result state kept removed after}
      (past : CrashRounds diff xs r last)
      (alloc : cachedNext (roundGen diff r) false = some x.1)
      (policy : x.2.1 = r.store.five)
      (run : replica.publish (cacheBarriers x other good) (roundGen diff r,false) r.store.five =
        ok (result,state))
      (pick : RestartChoice diff r x (firstVisible kept result) after) :
      CrashRounds diff (cacheCut xs r.head.val x kept removed result).2 after
        (acknowledged last x result)

theorem crashInvariant {diff xs r last} (hist : CrashRounds diff xs r last) :
    NamedHistory diff r ∧ CacheHistory r.head.val xs (roundGen diff r) false ∧
    (∀ y ∈ xs, y.2.1 = r.store.five) ∧ last ≤ r.head.val := by
  induction hist with
  | initial start cache uniform => exact ⟨.initial start,cache,uniform,le_rfl⟩
  | @reboot xs r last x other good result state kept removed after past alloc policy run pick ih =>
    obtain ⟨old,cache,uniform,lower⟩ := ih
    have fresh := (nextSpec (cacheInvariant cache).1).2 x.1
      (by rw [cachedEq ((cacheInvariant cache).2 rfl),alloc])
    have stateHist := barrierHistory cache x alloc run kept removed
    rw [(barrierCacheRun run).2] at stateHist
    have same : ∀ y ∈ xs, y.2.1 = x.2.1 := fun y hy => (uniform y hy).trans policy.symm
    have opened := (reopenCut cache x alloc same result kept removed stateHist [] (.refl _)).1
    have all : ∀ y ∈ (cacheCut xs r.head.val x kept removed result).2, y.2.1 = x.2.1 := by
      intro y hy
      have sub : y ∈ x::xs := by
        cases result <;> cases kept <;> cases removed <;> simp [cacheCut] at hy ⊢ <;> grind
      rcases List.mem_cons.mp sub with rfl|m
      · rfl
      · exact same y m
    generalize vis : firstVisible kept result = visible at pick
    cases pick with
    | hidden =>
      have count : (cacheCut xs r.head.val x kept removed result).1 = r.head.val := by
        cases result <;> cases kept <;> simp [firstVisible,cacheCut] at vis ⊢
      rw [count,selectedHead,vis] at opened
      refine ⟨old,opened,fun y hy => (all y hy).trans policy,?_⟩
      cases result <;> simp [firstVisible] at vis <;> exact lower
    | shown link done =>
      have number : after.head.val = x.1.val := congrArg (fun g : Gen => g.1.val) link
      have count : (cacheCut xs r.head.val x kept removed result).1 = after.head.val := by
        rw [number,fresh]
        cases result <;> cases kept <;> simp [firstVisible,cacheCut] at vis ⊢
      rw [count,selectedHead,vis] at opened
      have widthEq : after.store.five = x.2.1 := congrArg (fun g : Gen => g.2.1) link
      refine ⟨extendNamed old done,?_,fun y hy => (all y hy).trans widthEq.symm,?_⟩
      · rw [link]; exact opened
      · cases result <;> simp [acknowledged] <;> omega

theorem crashRead {diff xs r last} (hist : CrashRounds diff xs r last)
    (ghost : Nat → ReplicaVote.Slots) {tails listing probes}
    (walk : DirectoryWalk (dirents xs tails) listing [])
    (metadata : List.Forall₂ MatchesDirent probes listing) :
    let es := (probes.filter keepProbe).map normalizeProbe
    last ≤ r.head.val ∧
    replica.try_newest decimalProducer ⟨es,none,∅⟩ = ok (.Ok (some (roundGen diff r))) ∧
    readNamedFull r.files ghost r.vote r.head diff r.store = ok (some (raw r.bytes.val)) ∧
    ∃ p, readNamedPrior r.files ghost r.vote r.head diff r.store = ok (some p) ∧
      p.current = r.bytes := by
  obtain ⟨history,cache,uniform,lower⟩ := crashInvariant hist
  have valid := cacheInvariant cache
  have win := priorScan (target := roundGen diff r) valid.1
    (newestMember (valid.2 rfl)) uniform walk metadata
  exact ⟨lower,win.1,historyRead history ghost⟩

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
