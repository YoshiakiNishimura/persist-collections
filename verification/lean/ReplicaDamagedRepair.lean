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

def worldJob {w : World diff} (a : Request w) (head : Word)
    (fits : w.round.bytes.val.length ≤ vecLimit) : FreshJob diff where
  head := head
  bytes := w.round.bytes
  store := stagingStore a.d none
  p := ⟨[],[],w.round.bytes⟩
  encode := a.encode
  inner := a.inner
  codec := a.codec
  f := a.digest
  attempt := a.attempt
  device := a.device
  limit := fits

abbrev repairJob {s : Damaged diff} (a : UpdateAfter s) (head : Word)
    (fits : s.recovered.round.bytes.val.length ≤ vecLimit) :=
  worldJob (issued a) head fits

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
  simp [skipRepairHistory,q,worldJob,issued,damagedRequest]

def WorldObservation (w : World diff) (a : Request w) (fits :
    w.round.bytes.val.length ≤ vecLimit) (e : Event) (u : World diff) : Prop :=
  match cachedNext (roundGen diff w.round) false, e with
  | none, none => w.round.head.val = U64.max ∧ u = w
  | some head, some (result,tag) =>
    let q := worldJob a head fits
    q.publish w = ok (result,cacheAfter (roundGen diff w.round) q.gen result,tag) ∧
    tagOutcome tag = result ∧
    u.generations = (cacheCut w.generations w.round.head.val q.gen
      a.kept a.removed result).2 ∧
    u.round.head.val = (if firstVisible a.kept result then head.val
      else w.round.head.val) ∧
    w.last ≤ acknowledged w.last q.gen result ∧
    acknowledged w.last q.gen result ≤ u.last
  | _, _ => False

abbrev RepairObservation (s : Damaged diff) (a : UpdateAfter s) (fits :
    s.recovered.round.bytes.val.length ≤ vecLimit) :=
  WorldObservation s.recovered (issued a) fits

theorem writerBufferBound {head s os} (writer : Writer diff head s os) :
    s.current.val.length ≤ vecLimit := by
  cases writer with
  | start _ _ _ limit => exact limit
  | @step old prev origins next prior _ _ b limit run =>
    have legal := timelineOk (writerInvariant prior).1
    obtain ⟨t,eq,current,_⟩ := advanceOk diff prev b legal.1 legal.2
    rw [run,Result.ok.injEq,Option.some.injEq] at eq
    rw [eq,current]
    exact limit

theorem worldBufferBound (w : World diff) : w.round.bytes.val.length ≤ vecLimit := by
  obtain ⟨s,os,_,_,_,writer,current,_⟩ := historyReady (crashInvariant w.history).1
  rw [← current]
  exact writerBufferBound writer

theorem readBufferBound {w : World diff} {b : Buffer} (reading : readsImage w b) :
    b.val.length ≤ vecLimit := by
  rw [readUnique reading]
  exact worldBufferBound w

theorem worldRepair (w : World diff) (a : Request w)
    : ∃ e u, WorldObservation w a (worldBufferBound w) e u ∧ readsImage u w.round.bytes ∧
      MonotoneRead w u ∧
      AG (machine diff) (point u) (guarantee (machine diff) (version w)) := by
  have fits := worldBufferBound w
  cases alloc : cachedNext (roundGen diff w.round) false with
  | none =>
    have blocked := (cacheBlocked (crashInvariant w.history).2.1).mp alloc
    have mon : MonotoneRead w w :=
      ⟨le_rfl,RepeatedRecoveryCTL.same _⟩
    refine ⟨none,w,?_,imageOf _,mon,mon.ctl⟩
    simp [WorldObservation,alloc,show w.round.head.val = U64.max by simpa using blocked]
  | some head =>
    let q := worldJob a head fits
    obtain ⟨result,state,tag,cb⟩ := q.publishTotal w
    obtain ⟨u,gens,num,lo,hi,reading,mon,ctl⟩ := q.physicalRestart w alloc
      a.policy (imageOf w) a.blocks a.initial (fun _ _ => rfl)
      a.bad a.minority a.damage a.fault a.kept a.removed cb
    refine ⟨some (result,tag),u,?_,reading,mon,ctl⟩
    unfold WorldObservation
    rw [alloc]
    have st := (callbackReturn cb).2.2.2
    rw [st] at cb
    exact ⟨cb,(callbackSpec cb).2,gens,num,lo,hi⟩

theorem damagedRepair (s : Damaged diff) (a : UpdateAfter s)
    : ∃ e u, RepairObservation s a (worldBufferBound s.recovered) e u ∧ readsImage u s.origin.world.round.bytes ∧
      MonotoneRead s.recovered u ∧
      AG (machine diff) (point u) (guarantee (machine diff) (version s.recovered)) := by
  rw [← (recoverySpec s).2.2.2.2.2.2.1]
  exact worldRepair s.recovered (issued a)

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
