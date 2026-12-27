import ReplicaLocalEvidence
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

theorem cleanupCut (xs : List Gen) (x : Gen) (n : Nat) (removed : Bool) :
    cut xs x n cleanup true removed = retainedGenerations xs x n removed := by
  simp [cut,Replication.visible,retainedGenerations]

theorem activeLookup (before : Folders) (x : Gen) (n : Nat) (folder : Folder)
    (fresh : x.1.val = n+1) (removed : Bool) :
    folderCut before x n folder cleanup true removed x = some folder := by
  cases removed <;> simp [folderCut,Replication.visible,fresh]

theorem retireRecoveryCTL {c q w last} (h : History c q (w,cleanup,running) last)
    {n xs g} (hist : CacheHistory n xs g false)
    (x : Gen) (alloc : cachedNext g false = some x.1)
    {other good state tag}
    (run : replica.publish (fileCallbacks x other good) ((g,false),none) x.2.1 =
      ok (.Published,state,tag))
    {old active s t} (ret : Retirement old active s t) (removed : Bool)
    (policy : ∀ y ∈ xs, y.2.1 = x.2.1)
    (extras : List String) {es : List RawEntry}
    (order : es.Perm (extras.map stagedDir ++ baseline (retainedGenerations xs x n removed) []))
    (attrs : Side → Payload) (decode : Data → Option Replication.Bundle)
    (inner : Payload → Option Manifest)
    {before : Folders} (listed : ListsTree (folderParts before) xs)
    (rows : Nat → ReplicaSize.Row)
    (ev : FolderEvidence (Function.update before x (some (activeFolder s active rows)))
      x (activeFolder s active rows) inner decode (bundle w n attrs (chosen cleanup true))) :
    let side := chosen cleanup true
    let v := MigrationCTL.version w side
    state = (x,false) ∧ t.view active = s.view active ∧
    replica.try_newest decimalProducer ⟨es,none,∅⟩ = ok (.Ok (some x)) ∧
    (∃ (diff : Bool) (d : Storage) (chain : ChainImage) (os : List Word)
      (group : Replication.Group Manifest (fullPlan d.crc chain os)) (vote : Concrete group)
      (len : Word) (size : Size) (slots : Slots) (f : PairDigest),
      x.2.2 = (if diff then .diff else .log) ∧
      vote.five = x.2.1 ∧ group.decode = dec f (ReplicaName.name x) inner ∧
      len.val = size.val ∧ slots.val = ((activeFolder t active rows).rows x.2.1).map (ReplicaSize.gated len) ∧
      vote.slots = exactSlots size slots ∧
      ReplicaVote.read vote = ok (some (fullPlan d.crc chain os)) ∧
      readFull vote x.1 diff d = ok (some (raw chain.current.val)) ∧
      decoded decode x.1.val v.number (some (raw chain.current.val)) = some (attrs side,v)) ∧
    v.value.Valid ∧ Above v last ∧ AG engine (w,cleanup,recovered side) (guarantee engine last) := by
  obtain ⟨prior,valid⟩ := cacheInvariant hist
  have fresh := (nextSpec prior).2 x.1 (by rw [cachedEq (valid rfl),alloc])
  obtain ⟨cache,frame,winner⟩ := retirementScan hist x alloc run ret removed policy extras order
  have live := atCut prior x fresh cleanup true removed
  obtain ⟨_,covers,_⟩ := liveBaseline live
  have uniform : ∀ y ∈ publicEntries ((cut xs x n cleanup true removed).map Name.generation),
      y.2.1 = x.2.1 := by
    rw [covers,cleanupCut]
    intro y hy
    have mem : y ∈ x::xs := by
      unfold retainedGenerations at hy
      split at hy
      · exact (List.mem_filter.mp hy).1
      · exact hy
    rcases List.mem_cons.mp mem with rfl|member
    · rfl
    · exact policy y member
  have post := retireEvidence ret (by simp) ev
    (activeLookup before x n (activeFolder t active rows) fresh removed)
  obtain ⟨_,target,_,_,dir,_,branch,diff,d,chain,os,group,vote,len,size,slots,f,kind,wid,decoder,sz,io,actual,read,full,dec,safe⟩ :=
    folderCTL h prior x fresh true removed _ (by rw [covers]) x.2.1 uniform
      attrs decode inner listed (activeFolder t active rows) (by simpa [Replication.visible] using post)
  have selected : target = x ∧ dir = activeFolder t active rows := branch
  rcases selected with ⟨sel,dirEq⟩
  subst dir
  subst target
  exact ⟨cache,frame,winner,⟨diff,d,chain,os,group,vote,len,size,slots,f,kind,wid,decoder,sz,io,actual,read,full,dec⟩,safe⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
