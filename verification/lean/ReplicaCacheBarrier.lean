import ReplicaCache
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

abbrev CacheState := Gen × Bool

def cacheBarriers (x : Gen) (other : replica.Barrier → Bool) (good : Nat → Bool) :
    replica.Publication CacheState where
  run s op :=
    let pass := match op with
      | .Slot i => good i.val
      | _ => other op
    let next := match op with
      | .Rename => if pass then (s.1,true) else s
      | .Retire => (x,false)
      | _ => s
    ok (pass,next)

def cacheAfter (g x : Gen) : replica.Outcome → CacheState
  | .Rejected => (g,false)
  | .Uncertain => (g,true)
  | .Published => (x,false)

theorem barrierCacheEq (g x : Gen) (other : replica.Barrier → Bool) (good : Nat → Bool)
    (five : Bool) :
    replica.publish (cacheBarriers x other good) (g,false) five =
      (do let (r,_) ← replica.publish (barriers other good) () five
          ok (r,cacheAfter g x r)) := by
  cases five <;> simp [replica.publish,cacheBarriers,barriers]
  all_goals split_ifs <;> simp_all [cacheAfter]

theorem barrierCacheRun {g x : Gen} {other good five result state}
    (run : replica.publish (cacheBarriers x other good) (g,false) five = ok (result,state)) :
    replica.publish (barriers other good) () five = ok (result,()) ∧
    state = cacheAfter g x result := by
  rw [barrierCacheEq] at run
  cases eq : replica.publish (barriers other good) () five <;> simp [eq] at run
  grind

def cacheCut (xs : List Gen) (n : Nat) (x : Gen) (kept removed : Bool) :
    replica.Outcome → Nat × List Gen
  | .Rejected => (n,xs)
  | .Uncertain => if kept then (n+1,x::xs) else (n,xs)
  | .Published => (n+1, if removed then (x::xs).filter fun y => decide (y.1.val ≠ n)
      else x::xs)

theorem barrierHistory {n xs g} (hist : CacheHistory n xs g false)
    (x : Gen) (alloc : cachedNext g false = some x.1)
    {other good five result state}
    (run : replica.publish (cacheBarriers x other good) (g,false) five = ok (result,state))
    (kept removed : Bool) :
    let cut := cacheCut xs n x kept removed result
    CacheHistory cut.1 cut.2 state.1 state.2 := by
  rw [(barrierCacheRun run).2]
  cases result with
  | Rejected => exact .rejected hist
  | Uncertain =>
    cases kept
    · exact .uncertain hist x alloc false
    · exact .uncertain hist x alloc true
  | Published => exact .retired hist x alloc removed

theorem barrierCacheCTL {c q w last} (h : History c q (w,pinned,running) last)
    {live fd initial stageFS destination after syncStage renamed syncParent good}
    (steps : AtStage live fd initial stageFS)
    {n} {xs : List Gen} {g : Gen} (hist : CacheHistory n xs g false) (x : Gen) (alloc : cachedNext g false = some x.1)
    (five : Bool) (policy : ∀ y ∈ xs, y.2.1 = five) (next : x.2.1 = five)
    {state : CacheState} (run : replica.publish (cacheBarriers x
      (publishGates fd stageFS destination after syncStage renamed syncParent) good) (g,false) five =
      ok (.Uncertain,state))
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
    state = (g,true) ∧ ∃ target, replica.try_newest decimalProducer ⟨es,none,∅⟩ = ok (.Ok (some target)) ∧
      Runs decimalProducer ⟨es,none,∅⟩ none (pullsNeeded (classifiedEvents none [] es)) (.Ok (some target)) ∧
      (∃ diff storage, ∃ (m : Manifest) (g : Replication.Group Manifest m) (vote : Concrete g)
        (data : Data), readFull vote target.1 diff storage = ok (some data) ∧
        decoded decode target.1.val v.number (some data) = some (attrs side,v)) ∧
      v.value.Valid ∧ Above v last ∧ AG engine (w,switching,recovered side) (guarantee engine last) := by
  obtain ⟨plain,eq⟩ := barrierCacheRun run
  exact ⟨eq,cacheCTL h steps hist x alloc five policy next plain attrs decode inner
    listed rows tails distinct order outside atomic evidence⟩

-- The extracted caller ignores Retire's return value after SyncParent succeeds.
theorem retirementFailure {g x : Gen} {other good five result state}
    (run : replica.publish (cacheBarriers x other good) (g,false) five = ok (result,state))
    (renamed : result ≠ .Rejected) (synced : other .SyncParent = true)
    (cleanup : other .Retire = false) :
    result = .Published ∧ state = (x,false) ∧
      (cacheBarriers x other good).run (g,true) .Retire = ok (false,(x,false)) := by
  obtain ⟨plain,eq⟩ := barrierCacheRun run
  have pub := (gateFacts plain renamed).2.2.mpr synced
  exact ⟨pub,by rw [eq,pub]; rfl,by simp [cacheBarriers,cleanup]⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
