import ReplicaFreshRecovery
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

-- UnitFiles::link only invokes link_to when a prior directory exists.
def stagingStore (d : Storage) (base : Option Unit) : Storage :=
  { d with attempts := fun i j =>
    { d.attempts i j with linked := base.isSome && (d.attempts i j).linked } }

def repairJob {s : Damaged diff} (a : UpdateAfter s) (head : Word)
    (fits : s.recovered.round.bytes.val.length ≤ vecLimit) : FreshJob diff where
  head := head
  bytes := s.recovered.round.bytes
  store := stagingStore a.request.d none
  p := ⟨[],[],s.recovered.round.bytes⟩
  encode := a.request.encode
  inner := a.request.inner
  codec := a.request.codec
  f := a.request.digest
  attempt := a.request.attempt
  device := a.request.device
  limit := fits

theorem repairBinding {s : Damaged diff} (a : UpdateAfter s) (head : Word) (fits)
    (load : Unit → Result Unit) :
    let q := repairJob a head fits
    readsImage s.recovered q.bytes ∧
    (do
      let base ← loadPrior true s.recovered.round.head true load
      ok (stagingStore a.request.d base)) = ok q.store ∧
    ∀ i j, (q.store.attempts i j).linked = false := by
  intro q
  refine ⟨imageOf _,?_,fun _ _ => rfl⟩
  simp [skipRepairHistory,q,repairJob]

def RepairObservation (s : Damaged diff) (a : UpdateAfter s) (fits :
    s.recovered.round.bytes.val.length ≤ vecLimit) (e : Event) (u : World diff) : Prop :=
  match cachedNext (roundGen diff s.recovered.round) false, e with
  | none, none => s.recovered.round.head.val = U64.max ∧ u = s.recovered
  | some head, some (result,tag) =>
    let q := repairJob a head fits
    q.publish s.recovered = ok (result,cacheAfter (roundGen diff s.recovered.round) q.gen result,tag) ∧
    tagOutcome tag = result ∧
    u.generations = (cacheCut s.recovered.generations s.recovered.round.head.val q.gen
      a.request.kept a.request.removed result).2 ∧
    u.round.head.val = (if firstVisible a.request.kept result then head.val
      else s.recovered.round.head.val) ∧
    s.recovered.last ≤ acknowledged s.recovered.last q.gen result ∧
    acknowledged s.recovered.last q.gen result ≤ u.last
  | _, _ => False

theorem damagedRepair (s : Damaged diff) (a : UpdateAfter s)
    (fits : s.recovered.round.bytes.val.length ≤ vecLimit) :
    ∃ e u, RepairObservation s a fits e u ∧ readsImage u s.origin.world.round.bytes ∧
      MonotoneRead s.recovered u ∧
      AG (machine diff) (point u) (guarantee (machine diff) (version s.recovered)) := by
  rw [← (recoverySpec s).2.2.2.2.2.2.1]
  cases alloc : cachedNext (roundGen diff s.recovered.round) false with
  | none =>
    have blocked := (cacheBlocked (crashInvariant s.recovered.history).2.1).mp alloc
    have mon : MonotoneRead s.recovered s.recovered :=
      ⟨le_rfl,RepeatedRecoveryCTL.same _⟩
    refine ⟨none,s.recovered,?_,imageOf _,mon,mon.ctl⟩
    simp [RepairObservation,alloc,show s.recovered.round.head.val = U64.max by simpa using blocked]
  | some head =>
    let q := repairJob a head fits
    obtain ⟨input,_,unlinked⟩ := repairBinding a head fits (fun _ => ok ())
    obtain ⟨result,state,tag,cb⟩ := q.publishTotal s.recovered
    obtain ⟨u,gens,num,lo,hi,reading,mon,ctl⟩ := q.physicalRestart s.recovered alloc
      a.request.policy input a.request.blocks s.disk (fun j _ => unlinked 0 j)
      a.request.bad a.request.minority a.request.damage a.request.fault a.request.kept a.request.removed cb
    refine ⟨some (result,tag),u,?_,reading,mon,ctl⟩
    unfold RepairObservation
    rw [alloc]
    have st := (callbackReturn cb).2.2.2
    rw [st] at cb
    exact ⟨cb,(callbackSpec cb).2,gens,num,lo,hi⟩

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
