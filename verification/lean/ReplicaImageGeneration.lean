import ReplicaPairedImages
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

def nextHead (n : Nat) (kept : Bool) (r : replica.Outcome) :=
  if firstVisible kept r then n+1 else n

theorem liveCut {n xs} (live : Live n (xs : List Gen)) (x : Gen)
    (fresh : x.1.val = n+1) (kept removed : Bool) (r : replica.Outcome) :
    Live (nextHead n kept r) (cacheCut xs n x kept removed r).2 := by
  have new := Live.publish live x fresh
  cases r <;> cases kept <;> cases removed <;>
    first | exact live | exact new | exact Live.retire new n (by omega)

theorem observedHead {w t : World diff} {q : Request w} {r tag}
    (hit : observed q (some (r,tag)) t) :
    t.round.head.val = nextHead w.round.head.val q.kept r ∧
    t.last = if r = .Published then w.round.head.val+1 else w.last := by
  unfold observed at hit
  cases alloc : cachedNext (roundGen diff w.round) false <;> rw [alloc] at hit
  · contradiction
  rename_i h
  simp only at hit
  let x : Gen := (h,q.d.five,if diff then .diff else .log)
  have old := cacheInvariant (crashInvariant w.history).2.1
  have fresh : x.1.val = w.round.head.val + 1 :=
    (nextSpec old.1).2 h (by rw [cachedEq (old.2 rfl),alloc])
  have live := liveCut old.1 x fresh q.kept q.removed r
  have after := (cacheInvariant (crashInvariant t.history).2.1).1
  rw [hit.2.2.1] at after
  obtain ⟨a,ha,na⟩ := currentNumber after
  obtain ⟨b,hb,nb⟩ := currentNumber live
  change replica.newest source (cacheCut w.generations w.round.head.val x q.kept q.removed r).2 =
    ok (some a) at ha
  rw [ha,Result.ok.injEq,Option.some.injEq] at hb
  cases hb
  refine ⟨na.symm.trans nb,?_⟩
  rw [hit.2.2.2.1]
  cases r <;> simp [acknowledged]
  exact fresh

def scansHead (w : World diff) (n : Nat) : Prop :=
  w.round.head.val = n ∧ ∀ tails listing probes,
    DirectoryWalk (dirents w.generations tails) listing [] →
    List.Forall₂ MatchesDirent probes listing →
    replica.try_newest decimalProducer ⟨(probes.filter keepProbe).map normalizeProbe,none,∅⟩ =
      ok (.Ok (some (roundGen diff w.round)))

theorem scanned (w : World diff) : scansHead w w.round.head.val :=
  ⟨rfl,fun _ _ _ walk metadata =>
    (crashRead w.history (fun _ => w.round.vote.slots) walk metadata).2.1⟩

theorem uncertainHeads {E : Type} {s : Ledger diff} (c : Cycle s) (cause : replica.Barrier → E)
    {head l} (alloc : cachedNext (roundGen diff s.now.world.round) false = some head)
    (lost : lostRun c head cause = ok (.Uncertain,l)) :
    reuse l = ok false ∧ ∀ b : Bool, ∃ t e,
      cycleStep s (imageOp c (.replyLost b)) e t ∧
      SafeFrom s.now.world t.now.world ∧ ReaderSafe s t ∧
      actualEvent .Lost e = some (.Uncertain,l.inner.2) ∧
      t.now.world.last = s.now.world.last ∧
      scansHead t.now.world (if b then s.now.world.round.head.val+1 else s.now.world.round.head.val) ∧
      readsImage t.now.world (if b then c.request.bytes else s.now.world.round.bytes) := by
  obtain ⟨blocked,both⟩ := uncertainImages c cause alloc lost
  refine ⟨blocked,?_⟩
  intro b
  obtain ⟨t,e,step,safe,rs,ev,read⟩ := both b
  refine ⟨t,e,step,safe,rs,ev,?_,?_,read⟩ <;>
    cases e with
    | none => contradiction
    | some pair =>
      obtain ⟨r,tag⟩ := pair
      have eq : r = .Uncertain := congrArg Prod.fst (Option.some.inj ev)
      subst r
      obtain ⟨n,last⟩ := observedHead (cycleObservation step).1
      first | simpa using last | exact ⟨n,(scanned _).2⟩

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
