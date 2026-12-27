import ReplicaCapacity
import ReplicaFormat
import ReplicaPutSource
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

def recoveredPrior {diff history r last} (past : CrashRounds diff history r last)
    (ghost : Nat → ReplicaVote.Slots) : PriorImage :=
  (historyRead (crashInvariant past).1 ghost).2.choose

theorem stageExists {diff r} (ready : Ready diff r) (ghost : Nat → ReplicaVote.Slots)
    {p} (read : readNamedPrior r.files ghost r.vote r.head diff r.store = ok (some p))
    (bytes : Buffer) :
    ∃ xs, typedStage diff p.headers p.blocks p.current bytes = ok (some xs) := by
  rcases r with ⟨head,b,d,files,plan,g,v⟩
  obtain ⟨s,os,rs,m,extra,writer,_,eq,_,trace,writes,keep,dir⟩ := ready
  change plan = fullPlan d.crc s os at eq
  subst plan
  obtain ⟨q,found,headers,blocks,current,_⟩ :=
    priorFromNames writer trace writes keep dir v ghost
  change readNamedPrior files ghost v head diff d = ok (some p) at read
  rw [found,Result.ok.injEq,Option.some.injEq] at read
  subst p
  obtain ⟨_,xs,_,stage,_⟩ := writerSource writer q.headers q.blocks bytes headers blocks
  exact ⟨xs,by rw [current]; exact stage⟩

theorem recoveredStage {diff history r last} (past : CrashRounds diff history r last)
    (ghost : Nat → ReplicaVote.Slots) (bytes : Buffer) :
    let p := recoveredPrior past ghost
    ∃ xs, typedStage diff p.headers p.blocks p.current bytes = ok (some xs) :=
  stageExists (historyReady (crashInvariant past).1) ghost
    (historyRead (crashInvariant past).1 ghost).2.choose_spec.1 bytes

def stagedEdits {diff history r last} (past : CrashRounds diff history r last)
    (ghost : Nat → ReplicaVote.Slots) (bytes : Buffer) :=
  (recoveredStage past ghost bytes).choose

theorem stagedEditsIff {diff history r last} (past : CrashRounds diff history r last)
    (ghost : Nat → ReplicaVote.Slots) (bytes : Buffer) (xs : List DiskEdit) :
    let p := recoveredPrior past ghost
    typedStage diff p.headers p.blocks p.current bytes = ok (some xs) ↔
      stagedEdits past ghost bytes = xs := by
  intro p
  rw [(recoveredStage past ghost bytes).choose_spec,Result.ok.injEq,Option.some.injEq]
  rfl

def sealBytes (f : PairDigest) (pre body : Buffer) :=
  (trailerSpec (f (raw pre.val) (raw body.val))).choose

theorem sealBytesSpec (f : PairDigest) (pre body : Buffer) :
    replica.seal_trailer pairAdapter f pre body = ok (sealBytes f pre body) ∧
    raw (Array.to_slice (sealBytes f pre body)).val =
      digestBytes (f (raw pre.val) (raw body.val)) := by
  simp only [replica.seal_trailer,pairAdapter,bind_ok]
  exact (trailerSpec (f (raw pre.val) (raw body.val))).choose_spec

def generationHeader (g : Gen) : Buffer :=
  Slice.from ((ReplicaName.name g).map unpack) (by
    rw [List.length_map]
    exact le_trans (nameFits g) (by scalar_tac))

theorem headerSpec (g : Gen) :
    render g = ok (raw (generationHeader g).val) ∧
    raw (generationHeader g).val = ReplicaName.name g := by
  simp [renderEq,generationHeader,raw,List.map_map,Function.comp_def,unpack,UScalar.ofNatCore_val_eq]

structure DiskImage (diff : Bool) (r : NamedRound) where
  base : PartBacking
  src : ManifestSource diff r base
  backed : backs base r
  below : ∀ i, i < r.plan.parts.length → ∀ j, j < (width r.store.five).val →
    ∀ file, base.folder.parts (base.path i j) = some file → file.id < src.first

def DiskImage.ceiling {diff r} (img : DiskImage diff r) :=
  img.src.first + (width r.store.five).val

def IndependentRows (r : NamedRound) (base : PartBacking) :=
  ∀ i, i < r.plan.parts.length →
    (blockRow r.store.five base.folder.parts base.path i).Nodup

theorem bootstrap {diff history r last}
    (past : CrashRounds diff history r last)
    (head : Word) (bytes : Buffer) (store : Storage)
    (alloc : cachedNext (roundGen diff r) false = some head)
    (same : store.five = r.store.five)
    (ghost : Nat → ReplicaVote.Slots)
    (limit : bytes.val.length ≤ vecLimit)
    {live : Nat → Prop} {b : Blocks live store.five} {start final}
    (steps : PartSteps b.toPartPaths store head (recoveredPrior past ghost)
      (r.plan.parts.map Descriptor.origin) 0 (stagedEdits past ghost bytes) start final)
    (reads : InitialReads (d := store) b start.bytes head (recoveredPrior past ghost)
      (r.plan.parts.map Descriptor.origin) 0 (stagedEdits past ghost bytes))
    (bad : List Nat) (damage : PartKey → ReplicaSize.Row) (fault : Nat → ReplicaSize.Row)
    (budget : ∀ i, i < (stagedEdits past ghost bytes).length →
      2 * ((blockRow store.five final.names b.name i).map
        (fun j => bad.contains j)).count true < (width store.five).val)
    (mb : 2 * ((List.range (width store.five).val).map
      (fun j => bad.contains (b.floor + 5*(stagedEdits past ghost bytes).length+j))).count true < (width store.five).val)
    (f : PairDigest) (body : Buffer) (attempt : Nat → ReplicaSeal.Attempt)
    (device : replica.Barrier → Bool) (result : replica.Outcome)
    (inner : Payload → Option Manifest)
    (checked : inner (raw body.val) = some (writtenPlan store bytes
      (originsAt head (recoveredPrior past ghost) (r.plan.parts.map Descriptor.origin) 0 (stagedEdits past ghost bytes)) (stagedEdits past ghost bytes)))
    : let pre := generationHeader (head,store.five,if diff then .diff else .log)
    let other := checkedStage pre.len body.len (UScalar.ofNatCore vecLimit (by unfold vecLimit; scalar_tac)) device
    ∀ (_run : replica.publish (barriers other (fun i => completed (attempt i) pre body
      (Array.to_slice (sealBytes f pre body)))) () store.five = ok (result,()))
    (kept removed : Bool) (_visible : firstVisible kept result = true),
    let x : Gen := (head,store.five,if diff then .diff else .log)
    let cut := cacheCut history r.head.val x kept removed result
    let first := b.floor + 5*(stagedEdits past ghost bytes).length
    let out := fun i => output (attempt i) pre body (Array.to_slice (sealBytes f pre body))
    let disk : PartBacking := ⟨⟨final.names,fault⟩,b.name,
      putSlots final.bytes first out (width store.five).val⟩
    let rows := manifestResponse disk first bad fault
    ∃ next : NamedRound, next.bytes = bytes ∧ roundGen diff next = x ∧
      next.group.envelope = wire f (raw pre.val) (raw body.val) ∧
      next.group.envelope.length ≤ vecLimit ∧
      ReplicaVote.read next.vote = ok (some next.plan) ∧
      CompletedRound diff r next ∧ CrashRounds diff cut.2 next (acknowledged last x result) ∧
      acknowledged last x result ≤ next.head.val ∧
      (∀ slots, readNamedFull next.files slots next.vote next.head diff next.store =
        ok (some (raw bytes.val))) ∧
      (∃ img : DiskImage diff next, img.base.bytes = disk.bytes ∧ img.src.first = first ∧
        Refreshable diff cut.2 next (acknowledged last x result) img.base ∧
        ((∀ i, i < (stagedEdits past ghost bytes).length →
          (blockRow store.five final.names b.name i).Nodup) → IndependentRows next img.base) ∧
        ∀ k, k < b.floor → img.base.bytes k = start.bytes k) ∧
      ∃ (len : Word) (size : Size) (slots : ReplicaVote.Slots),
        len.val = size.val ∧
        slots.val = ((List.range (width store.five).val).map rows).map (ReplicaSize.gated len) ∧
        next.vote.slots = exactSlots size slots := by
  intro pre other run kept removed visible x cut first out disk rows
  have named : raw pre.val = ReplicaName.name x := (headerSpec x).2
  let p := recoveredPrior past ghost
  let xs := stagedEdits past ghost bytes
  have stage := (recoveredStage past ghost bytes).choose_spec
  have read : readNamedPrior r.files ghost r.vote r.head diff r.store = ok (some p) :=
    (historyRead (crashInvariant past).1 ghost).2.choose_spec.1
  have cache := (crashInvariant past).2.1
  have fresh := (nextSpec (cacheInvariant cache).1).2 head
    (by rw [cachedEq ((cacheInvariant cache).2 rfl),alloc])
  have inc : r.head.val < head.val := by omega
  have accepted : result ≠ .Rejected := by intro eq; simp [eq,firstVisible] at visible
  have capacity : (wire f (raw pre.val) (raw body.val)).length ≤ vecLimit :=
    acceptedCapacity f pre body (UScalar.ofNatCore vecLimit (by unfold vecLimit; scalar_tac)) device _ run accepted
  have fits := capacity.trans (Nat.div_le_self Usize.max 2)
  have enc := (sealBytesSpec f pre body).1
  obtain ⟨changes,stored⟩ := acceptedStore enc run accepted fits final.bytes first
  let plan := writtenPlan store bytes (originsAt head p (r.plan.parts.map Descriptor.origin) 0 xs) xs
  have writes : ∀ t, replica.seal_trailer pairAdapter f pre body = ok t →
      replica.publish (barriers other (fun i => completed (attempt i) pre body
        (Array.to_slice t))) () store.five = ok (result,()) ∧
      ∀ j, j < (width store.five).val →
        (disk.bytes (first+j)).map (fun v => v.val) =
          some (output (attempt j) pre body (Array.to_slice t)) := by
    intro t eq
    rw [enc,Result.ok.injEq] at eq
    subst t
    exact ⟨run,fun j hj => (stored j hj).1⟩
  let seed : VoteSeed x plan store.five disk :=
    ⟨first,f,pre,body,attempt,other,result,inner,named,checked,accepted,writes⟩
  obtain ⟨g,v,len,size,slots,env,_,policy,sz,io,actual,voted⟩ := seedVote seed bad fault mb
  let base : PartBacking := ⟨⟨final.names,rows⟩,b.name,final.bytes⟩
  let next : NamedRound := ⟨head,bytes,store,
    folderFiles base.folder b.name (snapshotOf base bad) store.five xs.length damage,plan,g,v⟩
  have done : CompletedRound diff r next :=
    .finish ghost read stage inc limit policy rfl (b := b) (fs := snapshotOf base bad)
      (folder := base.folder) steps rfl reads rfl budget damage rfl
  have cached : replica.publish (cacheBarriers x other (fun i => completed (attempt i)
      pre body (Array.to_slice (sealBytes f pre body)))) (roundGen diff r,false) r.store.five =
      ok (result,cacheAfter (roundGen diff r) x result) := by
    rw [barrierCacheEq,← same,run]
    simp only [bind_ok]
    rfl
  have reboot : CrashRounds diff cut.2 next (acknowledged last x result) := by
    apply CrashRounds.reboot (removed := removed) past alloc same cached
    rw [visible]
    exact .shown rfl done
  have count : next.plan.parts.length = xs.length := by
    obtain ⟨rows',write⟩ := writesFromSteps steps
    have len : (originsAt head p (r.plan.parts.map Descriptor.origin) 0 xs).length = xs.length := by
      rw [← (writeShape write).2,List.length_map,(writeShape write).1,List.length_map]
    change plan.parts.length = xs.length
    simp [plan,writtenPlan,len]
  let physical := replaceDisk base disk.bytes
  have back : backs physical next := by
    refine ⟨bad,damage,?_,?_⟩
    · intro i hi
      rw [count] at hi
      exact budget i hi
    · have apart : separated base next first :=
        steppedSeparation (r := next) (folder := base.folder) steps rfl rfl final.bytes
      rw [show physical = replaceDisk base disk.bytes from rfl,
        manifestFrame apart changes bad damage]
      unfold observeRound
      rw [count]
  let src : ManifestSource diff next physical :=
    ⟨first,f,pre,body,attempt,other,result,inner,named,checked,accepted,writes⟩
  have inv := crashInvariant reboot
  refine ⟨next,rfl,rfl,?_,?_,voted,done,reboot,inv.2.2.2,
    fun slots => (historyRead inv.1 slots).1,?_,len,size,slots,sz,io,actual⟩
  · rw [named]; exact env
  · change g.envelope.length ≤ vecLimit
    rw [env]
    rw [named] at capacity
    exact capacity
  · have below : ∀ i, i < next.plan.parts.length → ∀ j, j < (width next.store.five).val →
        ∀ file, physical.folder.parts (physical.path i j) = some file → file.id < src.first := by
      intro i hi j hj file hit
      rw [count] at hi
      change file.id < b.floor + 5*(stagedEdits past ghost bytes).length
      simpa using usedBelow steps i (Nat.zero_le _) (by simpa using hi) j hj file hit
    have refresh : Refreshable diff cut.2 next (acknowledged last x result) physical := by
      refine ⟨back,?_⟩
      intro mask corrupt small
      have apart : separated base next first :=
        steppedSeparation (r := next) (folder := base.folder) steps rfl rfl final.bytes
      rw [show physical = replaceDisk base disk.bytes from rfl,
        manifestFrame apart changes mask corrupt]
      apply CrashRounds.reboot (removed := removed) past alloc same cached
      rw [visible]
      refine .shown rfl ?_
      refine CompletedRound.finish ghost read stage inc limit policy rfl (b := b)
        (fs := snapshotOf base mask) (folder := base.folder) steps rfl reads rfl ?_ corrupt ?_
      · intro i hi
        exact small i (by rwa [count])
      · simp only [observeRound,count]; rfl
    refine ⟨⟨physical,src,back,below⟩,rfl,rfl,refresh,fun distinct i hi => distinct i (by rwa [count] at hi),?_⟩
    intro k hk
    have apart : k ∉ manifestIds first (width store.five).val := by
      intro mem
      obtain ⟨j,_,eq⟩ := List.mem_map.mp mem
      unfold first at eq
      omega
    exact (outsideManifest changes apart).trans ((blockFrame steps).1 k (by simpa using hk))

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
