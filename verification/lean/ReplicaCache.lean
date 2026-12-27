import ReplicaNextGeneration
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

def cachedNext (g : Gen) (failed : Bool) :=
  if failed then none else U64.checked_add g.1 1#u64

theorem cachedEq {g : Gen} {xs : List Gen}
    (scan : replica.newest source xs = ok (some g)) :
    nextNumber xs = ok (cachedNext g false) := by
  simp [nextNumber,scan,cachedNext]

theorem newestMember {g : Gen} {xs : List Gen}
    (scan : replica.newest source xs = ok (some g)) : g ∈ xs := by
  have mx : Maximal xs (xs.foldl ReplicaStorage.choose none) := maxScan xs [] none rfl
  rw [ReplicaStorage.newest,Result.ok.injEq] at scan
  rw [scan] at mx
  exact mx.1

theorem newestAt {n} {xs : List Gen} (live : Live n xs) (g : Gen)
    (member : g ∈ xs) (top : g.1.val = n) :
    replica.newest source xs = ok (some g) := by
  obtain ⟨y,e,h⟩ := currentNumber live
  have id : y.1 = g.1 := UScalar.eq_of_val_eq (h.trans top.symm)
  have same := List.inj_on_of_nodup_map (ReplicaNamespace.invariant live).1
    (newestMember e) member id
  rwa [← same]

inductive CacheHistory : Nat → List Gen → Gen → Bool → Prop where
  | opened {n xs g} (live : Live n xs) (scan : replica.newest source xs = ok (some g)) :
      CacheHistory n xs g false
  | rejected {n xs g} (prior : CacheHistory n xs g false) : CacheHistory n xs g false
  | uncertain {n xs g} (prior : CacheHistory n xs g false) (x : Gen)
      (alloc : cachedNext g false = some x.1) (visible : Bool) :
      CacheHistory (if visible then n+1 else n) (if visible then x::xs else xs) g true
  | retired {n xs g} (prior : CacheHistory n xs g false) (x : Gen)
      (alloc : cachedNext g false = some x.1) (removed : Bool) :
      CacheHistory (n+1) (if removed then (x::xs).filter fun y => decide (y.1.val ≠ n)
        else x::xs) x false
  | reopen {n xs g failed ys y} (prior : CacheHistory n xs g failed)
      (order : xs.Perm ys) (scan : replica.newest source ys = ok (some y)) :
      CacheHistory n ys y false

theorem cacheInvariant {n xs g failed} (hist : CacheHistory n xs g failed) :
    Live n xs ∧ (failed = false → replica.newest source xs = ok (some g)) := by
  induction hist with
  | opened live scan => exact ⟨live,fun _ => scan⟩
  | rejected _ ih => exact ih
  | reopen _ order scan ih => exact ⟨.enumerate ih.1 order,fun _ => scan⟩
  | uncertain _ x alloc visible ih =>
    have fresh := (nextSpec ih.1).2 x.1 (by rw [cachedEq (ih.2 rfl),alloc])
    refine ⟨?_,by simp⟩
    cases visible
    · exact ih.1
    · exact .publish ih.1 x fresh
  | @retired n xs g _ x alloc removed ih =>
    have fresh := (nextSpec ih.1).2 x.1 (by rw [cachedEq (ih.2 rfl),alloc])
    have pub := Live.publish ih.1 x fresh
    cases removed
    · exact ⟨pub,fun _ => newestAt pub x (by simp) fresh⟩
    · have live := Live.retire pub n (by omega)
      exact ⟨live,fun _ => newestAt live x (by simp [fresh]) fresh⟩

theorem cacheBlocked {n xs g failed} (hist : CacheHistory n xs g failed) :
    cachedNext g failed = none ↔ failed = true ∨ n = U64.max := by
  cases failed with
  | true => simp [cachedNext]
  | false =>
    obtain ⟨live,valid⟩ := cacheInvariant hist
    have e := (nextSpec live).1
    rw [cachedEq (valid rfl),Result.ok.injEq] at e
    simpa using e

theorem cacheCTL {c q w last} (h : History c q (w,pinned,running) last)
    {live fd initial stageFS destination after syncStage renamed syncParent good}
    (steps : AtStage live fd initial stageFS)
    {n} {xs : List Gen} {g : Gen} (hist : CacheHistory n xs g false) (x : Gen) (alloc : cachedNext g false = some x.1)
    (five : Bool) (policy : ∀ y ∈ xs, y.2.1 = five) (next : x.2.1 = five)
    (run : replica.publish (barriers
      (publishGates fd stageFS destination after syncStage renamed syncParent) good) () five =
      ok (.Uncertain,()))
    (attrs : Side → Payload) (decode : Data → Option Replication.Bundle)
    (inner : Payload → Option Manifest)
    {before : Folders} (listed : ListsTree (folderParts before) xs) (rows : Nat → ReplicaSize.Row)
    {actual : Folders}
    {es : List RawEntry} (tails : List String) (distinct : tails.Nodup)
    (order : es.Perm (listingCut (baseline xs tails) actual x))
    (outside : ∀ y, y ≠ x → actual y = before y)
    (atomic : actual x = none ∨ actual x = some ⟨stageFS.dirs fd,rows⟩)
    (evidence :
      let kept := decide (actual x ≠ none)
      let staged : Folder := ⟨stageFS.dirs fd,rows⟩
      let tree := actual
      let expected := bundle w n attrs (chosen switching kept)
      if Replication.visible switching kept then FolderEvidence tree x staged inner decode expected
      else ∀ old ∈ xs, old.1.val = n → ∀ dir, before old = some dir →
        FolderEvidence tree old dir inner decode expected) :
    let kept := decide (actual x ≠ none)
    let side := chosen switching kept
    let v := MigrationCTL.version w side
    ∃ target, replica.try_newest decimalProducer ⟨es,none,∅⟩ = ok (.Ok (some target)) ∧
      Runs decimalProducer ⟨es,none,∅⟩ none (pullsNeeded (classifiedEvents none [] es)) (.Ok (some target)) ∧
      (∃ diff storage, ∃ (m : Manifest) (g : Replication.Group Manifest m) (vote : Concrete g)
        (data : Data), readFull vote target.1 diff storage = ok (some data) ∧
        decoded decode target.1.val v.number (some data) = some (attrs side,v)) ∧
      v.value.Valid ∧ Above v last ∧ AG engine (w,switching,recovered side) (guarantee engine last) := by
  obtain ⟨prior,valid⟩ := cacheInvariant hist
  have allocated : nextNumber xs = ok (some x.1) := by rw [cachedEq (valid rfl),alloc]
  have fresh := (nextSpec prior).2 x.1 allocated
  obtain ⟨_,base,covers,unique⟩ := baselineFacts prior tails distinct
  exact listingCTL h steps prior x fresh five policy next run attrs decode inner listed
    rows base covers unique order outside atomic evidence

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
