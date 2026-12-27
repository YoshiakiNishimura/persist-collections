import ReplicaFreshCTL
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

structure FreshJob (diff : Bool) where
  head : Word
  bytes : Buffer
  store : Storage
  p : PriorImage
  encode : Manifest → Option Buffer
  inner : Payload → Option Manifest
  codec : ∀ m (buf : Buffer), encode m = some buf → inner (raw buf.val) = some m
  device : replica.Barrier → Bool
  f : PairDigest
  attempt : Nat → ReplicaSeal.Attempt
  limit : bytes.val.length ≤ vecLimit

namespace FreshJob
variable (q : FreshJob diff)

def gen : Gen := (q.head,q.store.five,if diff then .diff else .log)
def pre := generationHeader q.gen
def encoded := encodedRows q.encode q.store q.bytes q.head q.p [] [typedLiteral q.bytes]
def body := q.encoded.getD q.bytes
def gated := emitGate q.store q.head q.p [] [typedLiteral q.bytes] (codecGate q.encoded q.device)
def other := checkedStage q.pre.len q.body.len
  (UScalar.ofNatCore vecLimit (by unfold vecLimit; scalar_tac)) q.gated
def good := fun i => completed (q.attempt i) q.pre q.body (Array.to_slice (sealBytes q.f q.pre q.body))
def outputAt := fun i => output (q.attempt i) q.pre q.body (Array.to_slice (sealBytes q.f q.pre q.body))
def plan := writtenPlan q.store q.bytes [q.head] [typedLiteral q.bytes]

theorem decoded (gate : q.gated .Stage = true) :
    q.inner (raw q.body.val) = some q.plan := by
  obtain ⟨buf,enc,checked⟩ := acceptedEncoding q.inner q.codec gate
  change q.encoded = some buf at enc
  simp only [originsAt,noOldOrigin] at checked
  rw [body,enc,Option.getD_some]
  exact checked

theorem placedImage (positive : 0 < q.head.val) (gate : q.gated .Stage = true)
    {result} (run : replica.publish (barriers q.other q.good) () q.store.five = ok (result,()))
    (accepted : result ≠ .Rejected)
    {live} {b : Blocks live q.store.five} {start final}
    (steps : PartSteps b.toPartPaths q.store q.head q.p [] 0 [typedLiteral q.bytes] start final)
    (unlinked : ∀ j, j < (width q.store.five).val → (q.store.attempts 0 j).linked = false)
    (bad : List Nat) (damage : PartKey → ReplicaSize.Row) (fault : Nat → ReplicaSize.Row)
    (budget : 2 * ((blockRow q.store.five final.names b.name 0).map
      (fun j => bad.contains j)).count true < (width q.store.five).val)
    (mb : 2 * ((List.range (width q.store.five).val).map
      (fun j => bad.contains (b.floor + 5+j))).count true < (width q.store.five).val) :
    let first := b.floor + 5
    let disk : PartBacking := ⟨⟨final.names,fault⟩,b.name,
      putSlots final.bytes first q.outputAt (width q.store.five).val⟩
    let rows := manifestResponse disk first bad fault
    ∃ next : NamedRound, roundGen diff next = q.gen ∧ Ready diff next ∧ next.bytes = q.bytes ∧
      next.plan = q.plan ∧ ReplicaVote.read next.vote = ok (some next.plan) ∧
      ∃ (len : Word) (size : Size) (slots : ReplicaVote.Slots),
        len.val = size.val ∧
        slots.val = ((List.range (width q.store.five).val).map rows).map (ReplicaSize.gated len) ∧
        next.vote.slots = exactSlots size slots ∧
        ∃ img : DiskImage diff next, img.base.bytes = disk.bytes ∧ img.src.first = first ∧
          (∀ k, k < b.floor → img.base.bytes k = start.bytes k) ∧
          IndependentRows next img.base ∧
          ∀ mask corrupt, withinBudget img.base next mask →
            Ready diff (observeRound img.base next mask corrupt) := by
  intro first disk rows
  have named : raw q.pre.val = ReplicaName.name q.gen := (headerSpec q.gen).2
  have capacity : (wire q.f (raw q.pre.val) (raw q.body.val)).length ≤ vecLimit :=
    acceptedCapacity q.f q.pre q.body (UScalar.ofNatCore vecLimit (by unfold vecLimit; scalar_tac))
      q.gated _ run accepted
  have enc := (sealBytesSpec q.f q.pre q.body).1
  obtain ⟨changes,stored⟩ := acceptedStore enc run accepted
    (capacity.trans (Nat.div_le_self Usize.max 2)) final.bytes first
  let seed : VoteSeed q.gen q.plan q.store.five disk :=
    ⟨first,q.f,q.pre,q.body,q.attempt,q.other,result,q.inner,named,q.decoded gate,accepted,by
      intro t eq
      rw [enc,Result.ok.injEq] at eq
      subst t
      exact ⟨run,fun j hj => (stored j hj).1⟩⟩
  obtain ⟨g,v,len,size,slots,_,_,policy,sz,io,actual,voted⟩ := seedVote seed bad fault mb
  let base : PartBacking := ⟨⟨final.names,rows⟩,b.name,final.bytes⟩
  let next : NamedRound := ⟨q.head,q.bytes,q.store,
    folderFiles base.folder b.name (snapshotOf base bad) q.store.five 1 damage,q.plan,g,v⟩
  have count : next.plan.parts.length = 1 := rfl
  let physical := replaceDisk base disk.bytes
  have apart : separated base next first :=
    steppedSeparation (r := next) (folder := base.folder) steps (by simp only [originsAt,noOldOrigin]; rfl) rfl final.bytes
  have back : backs physical next := by
    refine ⟨bad,damage,?_,?_⟩
    · intro i hi
      rw [count] at hi
      have : i = 0 := by omega
      subst i
      exact budget
    · erw [show physical = replaceDisk base disk.bytes from rfl,
        manifestFrame apart changes bad damage]
      unfold observeRound
      rw [count]
  let src : ManifestSource diff next physical :=
    ⟨first,q.f,q.pre,q.body,q.attempt,q.other,result,q.inner,named,q.decoded gate,accepted,seed.writes⟩
  have below : ∀ i, i < next.plan.parts.length → ∀ j, j < (width next.store.five).val →
      ∀ file, physical.folder.parts (physical.path i j) = some file → file.id < src.first := by
    intro i hi j hj file hit
    rw [count] at hi
    change file.id < b.floor + 5
    simpa using usedBelow steps i (Nat.zero_le _) (by simpa using hi) j hj file hit
  have reads : InitialReads (d := q.store) b start.bytes q.head q.p [] 0 [typedLiteral q.bytes] := by
    refine ⟨?_,trivial⟩
    intro hn hx j hj linked
    rw [unlinked j hj] at linked
    contradiction
  refine ⟨next,rfl,?_,rfl,rfl,voted,len,size,slots,sz,io,actual,
    ⟨physical,src,back,below⟩,rfl,rfl,?_,?_,?_⟩
  · exact freshReady diff next q.p positive q.limit policy q.inner q.codec gate
      (q.decoded gate) (b := b) (fs := snapshotOf base bad) (folder := base.folder)
      steps rfl unlinked rfl budget damage rfl
  · intro k hk
    have outside : k ∉ manifestIds first (width q.store.five).val := by
      intro mem
      obtain ⟨j,_,eq⟩ := List.mem_map.mp mem
      unfold first at eq
      omega
    exact (outsideManifest changes outside).trans ((blockFrame steps).1 k (by simpa using hk))
  · intro i hi
    rw [count] at hi
    exact distinctRows steps (fun _ _ => rfl) reads i (Nat.zero_le _) (by simpa using hi)
  · intro mask corrupt small
    change Ready diff (observeRound physical next mask corrupt)
    erw [show physical = replaceDisk base disk.bytes from rfl,
      manifestFrame apart changes mask corrupt]
    exact freshReady diff _ q.p positive q.limit policy q.inner q.codec gate
      (q.decoded gate) (b := b) (fs := snapshotOf base mask) (folder := base.folder)
      steps rfl unlinked rfl (small 0 (by rw [count]; decide)) corrupt rfl

theorem placedVote (positive : 0 < q.head.val) (gate : q.gated .Stage = true)
    {result} (run : replica.publish (barriers q.other q.good) () q.store.five = ok (result,()))
    (accepted : result ≠ .Rejected)
    {live} {b : Blocks live q.store.five} {start final}
    (steps : PartSteps b.toPartPaths q.store q.head q.p [] 0 [typedLiteral q.bytes] start final)
    (unlinked : ∀ j, j < (width q.store.five).val → (q.store.attempts 0 j).linked = false)
    (bad : List Nat) (damage : PartKey → ReplicaSize.Row) (fault : Nat → ReplicaSize.Row)
    (budget : 2 * ((blockRow q.store.five final.names b.name 0).map
      (fun j => bad.contains j)).count true < (width q.store.five).val)
    (mb : 2 * ((List.range (width q.store.five).val).map
      (fun j => bad.contains (b.floor + 5+j))).count true < (width q.store.five).val) :
    let first := b.floor + 5
    let disk : PartBacking := ⟨⟨final.names,fault⟩,b.name,
      putSlots final.bytes first q.outputAt (width q.store.five).val⟩
    let rows := manifestResponse disk first bad fault
    ∃ next : NamedRound, roundGen diff next = q.gen ∧ Ready diff next ∧ next.bytes = q.bytes ∧
      next.plan = q.plan ∧ ReplicaVote.read next.vote = ok (some next.plan) ∧
      ∃ (len : Word) (size : Size) (slots : ReplicaVote.Slots),
        len.val = size.val ∧
        slots.val = ((List.range (width q.store.five).val).map rows).map (ReplicaSize.gated len) ∧
        next.vote.slots = exactSlots size slots := by
  obtain ⟨next,gen,ready,bytes,planEq,vote,len,size,slots,sz,io,actual,_⟩ :=
    q.placedImage positive gate run accepted (b := b) steps unlinked bad damage fault budget mb
  exact ⟨next,gen,ready,bytes,planEq,vote,len,size,slots,sz,io,actual⟩

end FreshJob
end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
