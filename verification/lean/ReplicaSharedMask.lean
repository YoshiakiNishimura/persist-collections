import ReplicaRevote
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

structure VoteSeed (generation : Gen) (plan : Manifest) (five : Bool) (base : PartBacking) where
  first : Nat
  digest : PairDigest
  pre : Buffer
  body : Buffer
  attempt : Nat → ReplicaSeal.Attempt
  other : replica.Barrier → Bool
  result : replica.Outcome
  inner : Payload → Option Manifest
  named : raw pre.val = ReplicaName.name generation
  checked : inner (raw body.val) = some plan
  accepted : result ≠ .Rejected
  writes : ∀ a, replica.seal_trailer pairAdapter digest pre body = ok a →
    let trailer := Array.to_slice a
    replica.publish (barriers other (fun i => completed (attempt i) pre body trailer))
      () five = ok (result,()) ∧
    ∀ j, j < (width five).val →
      (base.bytes (first+j)).map (fun v => v.val) = some (output (attempt j) pre body trailer)

abbrev ManifestSource (diff : Bool) (r : NamedRound) (base : PartBacking) :=
  VoteSeed (roundGen diff r) r.plan r.store.five base

def manifestResponse (base : PartBacking) (first : Nat) (bad : List Nat)
    (fault : Nat → ReplicaSize.Row) :=
  observedRows (snapshotOf base bad) (fun j => first+j) fault

theorem seedVote {generation plan five base} (src : VoteSeed generation plan five base)
    (bad : List Nat) (fault : Nat → ReplicaSize.Row)
    (budget : 2 * localFaults (snapshotOf base bad) src.first five <
      (width five).val) :
    let rows := manifestResponse base src.first bad fault
    ∃ (g : Replication.Group Manifest plan) (v : Concrete g) (len : Word)
      (size : Size) (slots : ReplicaVote.Slots),
      g.envelope = wire src.digest (ReplicaName.name generation) (raw src.body.val) ∧
      g.decode = dec src.digest (ReplicaName.name generation) src.inner ∧
      v.five = five ∧ len.val = size.val ∧
      slots.val = ((List.range (width five).val).map rows).map (ReplicaSize.gated len) ∧
      v.slots = exactSlots size slots ∧ ReplicaVote.read v = ok (some plan) := by
  intro rows
  obtain ⟨a,sealEq,derive⟩ := commitGroup src.digest src.pre src.body five src.attempt
    src.other src.result ((List.range (width five).val).map rows) (by simp)
    src.accepted src.inner src.checked
  obtain ⟨pub,written⟩ := src.writes a sealEq
  have count := localCount
    (fun i => output (src.attempt i) src.pre src.body (Array.to_slice a))
    (snapshotOf base bad) src.first fault 0 (width five).val
    (fun j _ hj _ => written j (by simpa using hj))
  rw [← List.range_eq_range'] at count
  obtain ⟨len,g,v,size,slots,env,decoder,rest⟩ :=
    derive pub (by rw [List.length_map,List.length_range]
                   exact lt_of_le_of_lt (Nat.mul_le_mul_left _ count) budget)
  rw [src.named] at env decoder
  exact ⟨g,v,len,size,slots,env,decoder,rest⟩

theorem sharedVote {diff r base} (src : ManifestSource diff r base)
    (bad : List Nat) (fault : Nat → ReplicaSize.Row)
    (budget : 2 * localFaults (snapshotOf base bad) src.first r.store.five <
      (width r.store.five).val) :
    let rows := manifestResponse base src.first bad fault
    ∃ (g : Replication.Group Manifest r.plan) (v : Concrete g) (len : Word)
      (size : Size) (slots : ReplicaVote.Slots),
      g.envelope = wire src.digest (ReplicaName.name (roundGen diff r)) (raw src.body.val) ∧
      g.decode = dec src.digest (ReplicaName.name (roundGen diff r)) src.inner ∧
      v.five = r.store.five ∧ len.val = size.val ∧
      slots.val = ((List.range (width r.store.five).val).map rows).map (ReplicaSize.gated len) ∧
      v.slots = exactSlots size slots ∧ ReplicaVote.read v = ok (some r.plan) := by
  exact seedVote src bad fault budget

theorem sharedRecovery {diff xs r last base} (h : Refreshable diff xs r last base)
    (src : ManifestSource diff r base)
    (bad : List Nat) (fault : Nat → ReplicaSize.Row) (damage : PartKey → ReplicaSize.Row)
    (parts : withinBudget base r bad)
    (budget : 2 * localFaults (snapshotOf base bad) src.first r.store.five <
      (width r.store.five).val) :
    let rows := manifestResponse base src.first bad fault
    ∃ (g : Replication.Group Manifest r.plan) (v : Concrete g) (len : Word)
      (size : Size) (slots : ReplicaVote.Slots),
      let updated := revote (observeRound base r bad damage) rows v
      updated.files = folderFiles (withManifest base rows).folder base.path (snapshotOf base bad)
        r.store.five r.plan.parts.length damage ∧
      ReplicaVote.read v = ok (some r.plan) ∧
      v.five = r.store.five ∧ len.val = size.val ∧
      slots.val = ((List.range (width r.store.five).val).map rows).map (ReplicaSize.gated len) ∧
      v.slots = exactSlots size slots ∧
      Refreshable diff xs updated last (withManifest base rows) ∧
      last ≤ updated.head.val ∧ ∀ ghost,
        readNamedFull updated.files ghost v r.head diff r.store = ok (some (raw r.bytes.val)) ∧
        ∃ p, readNamedPrior updated.files ghost v r.head diff r.store =
          ok (some p) ∧ p.current = r.bytes := by
  intro rows
  obtain ⟨g,v,len,size,slots,_,_,policy,sz,io,actual,voted⟩ := sharedVote src bad fault budget
  have updated := refreshRevote (reobserve h bad damage parts) rows v policy
  obtain ⟨history,_,_,lower⟩ := crashInvariant (refreshCurrent updated)
  refine ⟨g,v,len,size,slots,?_,voted,policy,sz,io,actual,updated,lower,historyRead history⟩
  exact changedFolder _ _ _ _ _ _ _

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
