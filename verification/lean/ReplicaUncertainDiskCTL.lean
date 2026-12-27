import ReplicaUncertainCallbacks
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

theorem uncertainDiskCTL {c q w last} (h : History c q (w,pinned,running) last)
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

    (priorRead : actual x = none → ∀ y ∈ xs, y.1.val = n → ∀ dir, before y = some dir →
      FolderEvidence before y dir inner decode (bundle w n attrs (chosen switching false))) :
    let kept := decide (actual x ≠ none)
    let side := chosen switching kept
    let v := MigrationCTL.version w side
    before x = none ∧ destination = none ∧ renamed = true ∧
    replica.publish (fileCallbacks x (publishGates fd stageFS destination after syncStage renamed syncParent)
      (fun i => completed (attempt i) pre body (Array.to_slice a))) ((g,false),none) x.2.1 =
      ok (.Uncertain,(g,true),some .SyncParent) ∧
    finalFS = postRename ∧ cachedNext g true = none ∧ ∃ target, replica.try_newest decimalProducer ⟨listing,none,∅⟩ = ok (.Ok (some target)) ∧
      Runs decimalProducer ⟨listing,none,∅⟩ none (pullsNeeded (classifiedEvents none [] listing)) (.Ok (some target)) ∧
      (∃ diff storage, ∃ (m : Manifest) (g : Replication.Group Manifest m) (vote : Concrete g)
        (data : Data), readFull vote target.1 diff storage = ok (some data) ∧
        decoded decode target.1.val v.number (some data) = some (attrs side,v)) ∧
      v.value.Valid ∧ Above v last ∧ AG engine (w,switching,recovered side) (guarantee engine last) := by

  let other := publishGates fd stageFS destination after syncStage renamed syncParent
  let rows := observedRows fs (fun i => b.floor + 5*edits.length + i) fault
  obtain ⟨_,dest,moved,_,_,cb⟩ := uncertainGates run g x
  rw [widthEq] at cb
  have fresh := (nextSpec (cacheInvariant hist).1).2 x.1
    (by rw [cachedEq ((cacheInvariant hist).2 rfl),alloc])
  have unused : before x = none := by
    by_contra used
    have mem := (listed x).mpr (by simpa [folderParts] using used)
    have bound := (ReplicaNamespace.invariant (cacheInvariant hist).1).2.1 x mem
    omega
  have result := pinnedCleanupCTL h steps hist x alloc x.2.1 policy rfl cb cleanup attrs
    decode inner listed rows tails distinct order extras more outside atomic
  suffices ev : _ from by
    obtain ⟨unchanged,_,_,safe⟩ := result ev
    exact ⟨unused,dest,moved,cb,unchanged,rfl,safe⟩
  by_cases present : actual x ≠ none
  · have lookup := atomic.resolve_left present
    have writes : ∀ z, replica.seal_trailer pairAdapter f pre body = ok z →
        replica.publish (diskPublisher pre body (Array.to_slice z) attempt
          (b.floor + 5*edits.length) (checkedStage pre.len body.len limit other))
          start d.five = ok (.Uncertain,finish) := by
      intro z hz
      rw [enc,Result.ok.injEq] at hz
      exact hz ▸ run
    obtain ⟨_,ev⟩ := diskRows actual x (stageFS.dirs fd) inner decode _ diff s os d kind writer
      widthEq codec f pre body attempt other .Uncertain named (by simp) checked limit readerLimit
      b prior old edits initial final items orig partRun names loads fs (by
        intro j hj
        simpa [publicSlots,folderParts,lookup] using observed present j hj)
      (budget present) fault lookup start finish initialFiles (observations present) writes
    simpa [present,Replication.visible,rows] using ev
  · have absent := not_not.mp present
    simp only [absent,ne_eq,not_true_eq_false,decide_false,Replication.visible,Bool.false_eq_true,ite_false]
    intro y mem top dir found
    have diffKey : y ≠ x := by rintro rfl; omega
    exact evidenceLocal (priorRead absent y mem top dir found)
      (by simp [folderParts,outside y diffKey])

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
