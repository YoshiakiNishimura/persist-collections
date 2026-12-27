import ReplicaUncertainDiskCTL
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

theorem cachedMaximum {n xs g} (hist : CacheHistory n xs g false)
    {y : Gen} (mem : y ∈ xs) (top : y.1.val = n) : y = g := by
  obtain ⟨live,scan⟩ := cacheInvariant hist
  have e := newestAt live y mem top
  rw [scan rfl] at e
  simpa using e.symm

theorem scanBaseline {n xs g} (hist : CacheHistory n xs g false)
    (uniform : ∀ y ∈ xs, y.2.1 = g.2.1) (tails : List String) :
    replica.try_newest decimalProducer ⟨baseline xs tails,none,∅⟩ = ok (.Ok (some g)) := by
  apply scanCached hist uniform tails
  simpa [baseline] using
    (List.perm_middle (l₁ := tails.map stagedDir) (l₂ := xs.map namedDir)
      (a := stringEntry "replicas.lock" false)).symm

theorem exactRestart {n xs g} (hist : CacheHistory n xs g false)
    (x : Gen) (alloc : cachedNext g false = some x.1)
    (policy : ∀ y ∈ xs, y.2.1 = x.2.1)
    {actual : Folders} (tails : List String) {es : List RawEntry}
    (order : es.Perm (listingCut (baseline xs tails) actual x)) :
    replica.try_newest decimalProducer ⟨es,none,∅⟩ =
      ok (.Ok (some (if actual x = none then g else x))) := by
  rw [decimalProducerEq,kernelOrder order,← decimalProducerEq]
  unfold listingCut
  split
  · have eq := policy g (newestMember ((cacheInvariant hist).2 rfl))
    exact scanBaseline hist (fun y hy => (policy y hy).trans eq.symm) tails
  · have fresh := (nextSpec (cacheInvariant hist).1).2 x.1
      (by rw [cachedEq ((cacheInvariant hist).2 rfl),alloc])
    have live := Live.publish (cacheInvariant hist).1 x fresh
    have newHist := CacheHistory.opened live (newestAt live x (by simp) fresh)
    have uniform : ∀ y ∈ x::xs, y.2.1 = x.2.1 := by
      rw [List.forall_mem_cons]
      exact ⟨rfl,policy⟩
    have perm : (namedDir x :: baseline xs tails).Perm (baseline (x::xs) tails) := by
      simpa [baseline] using
        (List.perm_middle (l₁ := stringEntry "replicas.lock" false :: tails.map stagedDir)
          (l₂ := xs.map namedDir) (a := namedDir x)).symm
    change replica.try_newest decimalProducer ⟨namedDir x :: baseline xs tails,none,∅⟩ = _
    rw [decimalProducerEq,kernelOrder perm,← decimalProducerEq]
    exact scanBaseline newHist uniform tails

theorem distinctNext {n xs g} (hist : CacheHistory n xs g false)
    (x : Gen) (alloc : cachedNext g false = some x.1) : g ≠ x := by
  obtain ⟨live,scan⟩ := cacheInvariant hist
  have fresh := (nextSpec live).2 x.1 (by rw [cachedEq (scan rfl),alloc])
  have le := (ReplicaNamespace.invariant live).2.1 g (newestMember (scan rfl))
  rintro rfl
  omega

theorem exactUncertainCTL {c q w last} (h : History c q (w,pinned,running) last)
    {live fd startFS stageFS destination after syncStage renamed syncParent}
    (steps : AtStage live fd startFS stageFS)
    {n} {xs : List Gen} {g : Gen} (hist : CacheHistory n xs g false) (x : Gen) (alloc : cachedNext g false = some x.1)

    (policy : ∀ y ∈ xs, y.2.1 = x.2.1)
    {statOK postRename finalFS} (cleanup : linuxFinish fd statOK (some .Uncertain) postRename finalFS)
    (attrs : Side → Payload) (decode : Data → Option Replication.Bundle)
    (inner : Payload → Option Manifest)
    {before : Folders} (listed : ListsTree (folderParts before) xs)
    {actual : Folders}
    (diff : Bool) (s : ChainImage) (os : List Word) (d : Storage)
      (kind : x.2.2 = if diff then .diff else .log)
      (writer : Writer diff x.1 s os)
      (widthEq : d.five = x.2.1)
      (codec : decode (raw s.current.val) = some (bundle w n attrs (chosen switching true)))
      (f : PairDigest) (pre body : Buffer) (attempt : Nat → Attempt)
      (named : raw pre.val = ReplicaName.name x)
      (checked : inner (raw body.val) = some (fullPlan d.crc s os))
      (limit : Size) (readerLimit : limit.val = vecLimit)
      {partLive : Nat → Prop} (b : Blocks partLive d.five) (prior : PriorImage)
      (old : List Word) (edits : List DiskEdit) (initial : Nat → Item) (final : Staging)
      (items : edits.map toEdit = entries s) (orig : originsAt x.1 prior old 0 edits = os)
      (partRun : PartSteps b.toPartPaths d x.1 prior old 0 edits (beginStage initial) final)
      (names : final.names = stageFS.dirs fd)
      (loads : InitialReads (d := d) b initial x.1 prior old 0 edits)
      (fs : Inodes)
      (observed : actual x ≠ none → ∀ j, j < edits.length →
        (d.observed j).val = publicSlots d fs b (fun _ => some (stageFS.dirs fd)) x j)
      (budget : actual x ≠ none → 2 * fs.bad.length < (width d.five).val)
      (fault : Nat → ReplicaSize.Row)
      (start finish : DiskBytes) (initialFiles : asItems start = final.bytes)
      (observations : actual x ≠ none → fs.stored = asItems finish)
      (a : Array Std.U8 4#usize) (enc : replica.seal_trailer pairAdapter f pre body = ok a)
      (run :
        replica.publish (diskPublisher pre body (Array.to_slice a) attempt
          (b.floor + 5*edits.length) (checkedStage pre.len body.len limit (publishGates fd stageFS destination after syncStage renamed syncParent)))
          start d.five = ok (.Uncertain,finish))

    {es : List RawEntry} (tails : List String) (distinct : tails.Nodup)
    (order : es.Perm (listingCut (baseline xs tails) actual x))
    (extras : List String) {listing : List RawEntry} (more : listing.Perm (extras.map stagedDir ++ es))
    (outside : ∀ y, y ≠ x → actual y = before y)
    (atomic : actual x = none ∨ actual x = some ⟨stageFS.dirs fd,observedRows fs (fun i => b.floor + 5*edits.length + i) fault⟩)

    (priorRead : actual x = none → ∀ dir, before g = some dir →
      FolderEvidence before g dir inner decode (bundle w n attrs (chosen switching false))) :
    let kept := decide (actual x ≠ none)
    let side := chosen switching kept
    let v := MigrationCTL.version w side
    before x = none ∧ destination = none ∧ renamed = true ∧
    replica.publish (fileCallbacks x (publishGates fd stageFS destination after syncStage renamed syncParent)
      (fun i => completed (attempt i) pre body (Array.to_slice a))) ((g,false),none) x.2.1 =
      ok (.Uncertain,(g,true),some .SyncParent) ∧
    finalFS = postRename ∧ cachedNext g true = none ∧ g ≠ x ∧ ∃ target, target = (if actual x = none then g else x) ∧ replica.try_newest decimalProducer ⟨listing,none,∅⟩ = ok (.Ok (some target)) ∧
      Runs decimalProducer ⟨listing,none,∅⟩ none (pullsNeeded (classifiedEvents none [] listing)) (.Ok (some target)) ∧
      (∃ diff storage, ∃ (m : Manifest) (g : Replication.Group Manifest m) (vote : Concrete g)
        (data : Data), readFull vote target.1 diff storage = ok (some data) ∧
        decoded decode target.1.val v.number (some data) = some (attrs side,v)) ∧
      v.value.Valid ∧ Above v last ∧ AG engine (w,switching,recovered side) (guarantee engine last) := by


  have result := uncertainDiskCTL h steps hist x alloc policy cleanup attrs decode inner listed
    diff s os d kind writer widthEq codec f pre body attempt named checked limit readerLimit
    b prior old edits initial final items orig partRun names loads fs observed budget fault start
    finish initialFiles observations a enc run tails distinct order extras more outside atomic
    (by
      intro absent y mem top
      rw [cachedMaximum hist mem top]
      exact priorRead absent)
  obtain ⟨unused,dest,moved,cb,unchanged,blocked,target,scan,rest⟩ := result
  have eq := (orphanScan extras es listing more).trans (exactRestart hist x alloc policy tails order)
  rw [scan] at eq
  exact ⟨unused,dest,moved,cb,unchanged,blocked,distinctNext hist x alloc,target,
    by simpa using eq,scan,rest⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
