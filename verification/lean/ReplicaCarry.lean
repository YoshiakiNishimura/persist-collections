import ReplicaProgram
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

variable {diff : Bool} {r : NamedRound}

def Preserves (img : DiskImage diff r) (disk : Nat → Item) :=
  ∀ k, k < img.ceiling → disk k = img.base.bytes k

def footprint (img : DiskImage diff r) : List Nat :=
  ((List.range r.plan.parts.length).flatMap fun i =>
    (List.range (width r.store.five).val).filterMap fun j =>
      (img.base.folder.parts (img.base.path i j)).map Target.id) ++
    manifestIds img.src.first (width r.store.five).val

theorem footprintSpec (img : DiskImage diff r) (k : Nat) :
    k ∈ footprint img ↔
      (∃ i, i < r.plan.parts.length ∧ ∃ j, j < (width r.store.five).val ∧
        ∃ file, img.base.folder.parts (img.base.path i j) = some file ∧ file.id = k) ∨
      ∃ j, j < (width r.store.five).val ∧ img.src.first + j = k := by
  simp only [footprint,manifestIds,List.mem_append,List.mem_flatMap,List.mem_range,
    List.mem_filterMap,Option.map_eq_some_iff,List.mem_map]

theorem manifestMember (img : DiskImage diff r) (j : Nat) (hj : j < (width r.store.five).val) :
    img.src.first + j ∈ footprint img :=
  (footprintSpec img _).mpr (.inr ⟨j,hj,rfl⟩)

def Agrees (img : DiskImage diff r) (disk : Nat → Item) :=
  ∀ k, k ∈ footprint img → disk k = img.base.bytes k

theorem Preserves.agrees {img : DiskImage diff r} {disk} (h : Preserves img disk) :
    Agrees img disk := by
  intro k hk
  apply h
  unfold DiskImage.ceiling
  rcases (footprintSpec img k).mp hk with ⟨i,hi,j,hj,file,hit,rfl⟩|⟨j,hj,rfl⟩
  · exact lt_of_lt_of_le (img.below i hi j hj file hit) (Nat.le_add_right _ _)
  · omega

theorem observeLive (img : DiskImage diff r) {disk}
    (stable : Agrees img disk) (bad : List Nat) (damage : PartKey → ReplicaSize.Row) :
    observeRound (replaceDisk img.base disk) r bad damage = observeRound img.base r bad damage := by
  have files : folderFiles img.base.folder img.base.path (snapshotOf (replaceDisk img.base disk) bad)
      r.store.five r.plan.parts.length damage =
      folderFiles img.base.folder img.base.path (snapshotOf img.base bad) r.store.five r.plan.parts.length damage := by
    unfold folderFiles partFiles
    congr 2
    apply List.map_congr_left
    intro k hk
    obtain ⟨i,hi,mem⟩ := List.mem_flatMap.mp hk
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
    cases hit : img.base.folder.parts (img.base.path i j) with
    | none => simp [folderResponse,hit]
    | some file =>
      have unchanged := stable file.id ((footprintSpec img file.id).mpr
        (.inl ⟨i,List.mem_range.mp hi,j,List.mem_range.mp hj,file,hit,rfl⟩))
      simp [folderResponse,hit,observedRows,snapshotOf,replaceDisk,unchanged]; split <;> simp_all
  unfold observeRound
  simp only [replaceDisk] at files ⊢
  rw [files]

def carryLive (img : DiskImage diff r) {disk} (stable : Agrees img disk) : DiskImage diff r where
  base := replaceDisk img.base disk
  src := { img.src with
    writes := by
      intro a enc
      obtain ⟨run,stored⟩ := img.src.writes a enc
      refine ⟨run,?_⟩
      intro j hj
      simp only [replaceDisk,stable _ (manifestMember img j hj)]
      exact stored j hj }
  backed := by
    obtain ⟨bad,damage,budget,eq⟩ := img.backed
    exact ⟨bad,damage,budget,(observeLive img stable bad damage).trans eq⟩
  below := img.below

theorem liveRows (img : DiskImage diff r) {disk} (stable : Agrees img disk)
    (bad : List Nat) (fault : Nat → ReplicaSize.Row) (j : Nat)
    (hj : j < (width r.store.five).val) :
    manifestResponse (carryLive img stable).base img.src.first bad fault j =
      manifestResponse img.base img.src.first bad fault j := by
  have eq := stable (img.src.first+j) (manifestMember img j hj)
  simp [carryLive,replaceDisk,manifestResponse,observedRows,snapshotOf,eq]; split <;> simp_all

def carry (img : DiskImage diff r) {disk} (stable : Preserves img disk) :=
  carryLive img stable.agrees

theorem observePreserved (img : DiskImage diff r) {disk} (stable : Preserves img disk)
    (bad : List Nat) (damage : PartKey → ReplicaSize.Row) :
    observeRound (replaceDisk img.base disk) r bad damage = observeRound img.base r bad damage :=
  observeLive img stable.agrees bad damage

theorem carryRows (img : DiskImage diff r) {disk} (stable : Preserves img disk)
    (bad : List Nat) (fault : Nat → ReplicaSize.Row) (j : Nat)
    (hj : j < (width r.store.five).val) :
    manifestResponse (carry img stable).base img.src.first bad fault j =
      manifestResponse img.base img.src.first bad fault j :=
  liveRows img stable.agrees bad fault j hj

theorem preservesStaging (img : DiskImage diff r) {live d} {b : Blocks live (Storage.five d)}
    {head p os xs final} (floor : img.ceiling ≤ b.floor)
    (steps : PartSteps b.toPartPaths d head p os 0 xs (beginStage img.base.bytes) final)
    {disk} (writes : ManifestWrites (manifestIds (b.floor + 5*xs.length) (width d.five).val)
      final.bytes disk) : Preserves img disk := by
  intro k hk
  have out : k ∉ manifestIds (b.floor + 5*xs.length) (width d.five).val := by
    intro hit
    obtain ⟨j,_,eq⟩ := List.mem_map.mp hit
    omega
  exact (outsideManifest writes out).trans ((blockFrame steps).1 k (by omega))

theorem handoff {diff history r last}
    (past : CrashRounds diff history r last)
    (old : DiskImage diff r)
    (head : Word) (bytes : Buffer) (store : Storage)
    (alloc : cachedNext (roundGen diff r) false = some head)
    (same : store.five = r.store.five)
    (ghost : Nat → ReplicaVote.Slots)
    (limit : bytes.val.length ≤ vecLimit)
    {live : Nat → Prop} {b : Blocks live store.five} {final} (floor : old.ceiling ≤ b.floor)
    (steps : PartSteps b.toPartPaths store head (recoveredPrior past ghost)
      (r.plan.parts.map Descriptor.origin) 0 (stagedEdits past ghost bytes) (beginStage old.base.bytes) final)
    (reads : InitialReads (d := store) b old.base.bytes head (recoveredPrior past ghost)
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
    ∃ next : NamedRound, next.bytes = bytes ∧ roundGen diff next = x ∧
      next.group.envelope = wire f (raw pre.val) (raw body.val) ∧
      next.group.envelope.length ≤ vecLimit ∧
      ReplicaVote.read next.vote = ok (some next.plan) ∧
      CompletedRound diff r next ∧ CrashRounds diff cut.2 next (acknowledged last x result) ∧
      acknowledged last x result ≤ next.head.val ∧
      (∀ slots, readNamedFull next.files slots next.vote next.head diff next.store =
        ok (some (raw bytes.val))) ∧
      ∃ (img : DiskImage diff next) (prior : DiskImage diff r),
        img.base.bytes = disk.bytes ∧ prior.base.bytes = img.base.bytes ∧
        prior.base.folder = old.base.folder ∧ Preserves old img.base.bytes ∧
        old.ceiling ≤ img.src.first ∧ Refreshable diff cut.2 next (acknowledged last x result) img.base ∧
        ((∀ i, i < (stagedEdits past ghost bytes).length →
          (blockRow store.five final.names b.name i).Nodup) → IndependentRows next img.base) := by
  intro pre other run kept removed visible x cut first out disk
  obtain ⟨next,be,ge,env,fit,voted,done,reboot,bound,full,⟨img,eq,atFirst,refresh,rows,stable⟩,_⟩ :=
    bootstrap past head bytes store alloc same ghost limit (b := b)
      (start := beginStage old.base.bytes) steps reads bad damage fault budget mb
      f body attempt device result inner checked run kept removed visible
  have preserved : Preserves old img.base.bytes := fun k hk =>
    stable k (lt_of_lt_of_le hk floor)
  refine ⟨next,be,ge,env,fit,voted,done,reboot,bound,full,img,carry old preserved,eq,
    rfl,rfl,preserved,?_,refresh,rows⟩
  rw [atFirst]
  exact le_trans floor (Nat.le_add_right _ _)

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
