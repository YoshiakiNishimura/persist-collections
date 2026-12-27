import ReplicaObservedBootCTL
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
open MigrationCTL.Phase

def secondGen (five : Bool) (kind : UnitKind) : Gen := (2#u64,five,kind)

def allocateAfter (g : Gen) (blocked : Bool) (kind : UnitKind) : Option Gen :=
  (cachedNext g blocked).map fun n => (n,g.2.1,kind)

def planAfterOpen (es : List RawEntry) (rows : List ReplicaSize.Row) (f : PairDigest)
    (kind : UnitKind) : Result (Option (Gen × Buffer)) := do
  let opened ← openWhole es rows f
  ok (opened.bind fun pair => (allocateAfter pair.1 false kind).bind fun x =>
    (typedBlock (ReplicaName.name x)).map fun pre => (x,pre))

theorem secondAllocation (five : Bool) (kind : UnitKind) :
    cachedNext (firstGen five .whole) false = some (secondGen five kind).1 := by
  simp [cachedNext,firstGen,secondGen,U64.checked_add]
  decide +kernel

theorem planSecond {es five rows f header payload}
    (present : BootPresent es (firstGen five .whole))
    (named : raw header.val = ReplicaName.name (firstGen five .whole))
    (vote : EnvelopeRead five rows f header payload) (kind : UnitKind) :
    let x := secondGen five kind
    ∃ pre, planAfterOpen es rows f kind = ok (some (x,pre)) ∧
      raw pre.val = ReplicaName.name x ∧ checkedName pre = ok (some x) ∧
      x.2.1 = five ∧ firstGen five .whole ≠ x := by
  intro x
  obtain ⟨opened,hist⟩ := openWholeBoot present named vote
  obtain ⟨bytes,pre,rendered,typed,eq,check⟩ := renderedBuffer x (by simp [x,secondGen])
  rw [renderEq,Result.ok.injEq] at rendered
  subst bytes
  have alloc : allocateAfter (firstGen five .whole) false kind = some x := by
    rw [allocateAfter,secondAllocation five kind]; rfl
  refine ⟨pre,?_,eq,check,rfl,distinctNext hist x (secondAllocation five kind)⟩
  simp [planAfterOpen,opened,alloc,typed]

theorem diskCacheStep {n xs g} (hist : CacheHistory n xs g false)
    (x : Gen) (alloc : cachedNext g false = some x.1)
    {pre body trailer attempt base other start r disk}
    (run : replica.publish (diskPublisher pre body trailer attempt base other) start x.2.1 =
      ok (r,disk)) (kept removed : Bool) :
    let state := cacheAfter g x r
    let cut := cacheCut xs n x kept removed r
    (∃ good tag, replica.publish (fileCallbacks x other good) ((g,false),none) x.2.1 =
      ok (r,state,tag)) ∧ CacheHistory cut.1 cut.2 state.1 state.2 := by
  obtain ⟨_,good,plain⟩ := actualBarriers run
  obtain ⟨result,state,tag,cb⟩ := callbackTotal g x other good x.2.1
  have cache := (callbackSpec cb).1
  obtain ⟨projected,eq⟩ := barrierCacheRun cache
  rw [plain,Result.ok.injEq,Prod.mk.injEq] at projected
  subst state
  rw [projected.1]
  exact ⟨⟨good,tag,cb⟩,barrierHistory hist x alloc cache kept removed⟩

theorem secondDiskStep {es five rows f header payload}
    (present : BootPresent es (firstGen five .whole))
    (named : raw header.val = ReplicaName.name (firstGen five .whole))
    (vote : EnvelopeRead five rows f header payload) (kind : UnitKind)
    {x pre} (planned : planAfterOpen es rows f kind = ok (some (x,pre)))
    {body a attempt base other start r disk}
    (enc : replica.seal_trailer pairAdapter f pre body = ok a)
    (run : replica.publish (diskPublisher pre body (Array.to_slice a) attempt base other)
      start x.2.1 = ok (r,disk)) (kept removed : Bool) :
    let g := firstGen five .whole
    let state := cacheAfter g x r
    let cut := cacheCut [g] 1 x kept removed r
    x = secondGen five kind ∧ checkedName pre = ok (some x) ∧
    CacheHistory cut.1 cut.2 state.1 state.2 ∧
    (r ≠ .Rejected → ∀ i, i < (width five).val →
      (disk (base+i)).map raw = some (wire f (ReplicaName.name x) (raw body.val))) := by
  obtain ⟨p,plan,bytes,check,_⟩ := planSecond present named vote kind
  rw [planned,Result.ok.injEq,Option.some.injEq,Prod.mk.injEq] at plan
  obtain ⟨rfl,rfl⟩ := plan
  have hist := (openWholeBoot present named vote).2
  refine ⟨rfl,check,(diskCacheStep hist _ (secondAllocation five kind) run kept removed).2,?_⟩
  intro accepted i hi
  rw [← bytes]
  exact sequenceWire enc (publishSequence run accepted).1 i hi

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
