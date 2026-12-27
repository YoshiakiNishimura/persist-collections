import ReplicaLiveListing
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

def nextNumber (xs : List Gen) : Result (Option Word) := do
  let current ← replica.newest source xs
  let n := match current with
    | none => 0#u64
    | some g => g.1
  ok (U64.checked_add n 1#u64)

theorem currentNumber {n} {xs : List Gen} (prior : Live n xs) :
    ∃ g, replica.newest source xs = ok (some g) ∧ g.1.val = n := by
  obtain ⟨_,upper,x,hx,top,_⟩ := ReplicaNamespace.invariant prior
  have mx : Maximal xs (xs.foldl ReplicaStorage.choose none) := maxScan xs [] none rfl
  rw [ReplicaStorage.newest]
  cases eq : xs.foldl ReplicaStorage.choose none with
  | none =>
    rw [eq] at mx
    change xs = [] at mx
    simp [mx] at hx
  | some g =>
    rw [eq] at mx
    obtain ⟨mem,all⟩ := mx
    exact ⟨g,rfl,le_antisymm (upper g mem) (top ▸ all x hx)⟩

theorem nextSpec {n} {xs : List Gen} (prior : Live n xs) :
    (nextNumber xs = ok none ↔ n = U64.max) ∧
    ∀ i, nextNumber xs = ok (some i) → i.val = n+1 := by
  obtain ⟨g,e,h⟩ := currentNumber prior
  have bound : g.1.val ≤ U64.max := by scalar_tac
  have spec := U64.checked_add_bv_spec g.1 1#u64
  unfold nextNumber
  rw [e]
  cases eq : U64.checked_add g.1 1#u64 with
  | none =>
    rw [eq] at spec
    have overflow : U64.max < g.1.val + 1 := spec
    simp [eq]
    omega
  | some i =>
    rw [eq] at spec
    have val : i.val = g.1.val + 1 := spec.2.1
    have fits : i.val ≤ U64.max := by scalar_tac
    simp [eq]
    omega

theorem firstNumber : nextNumber [] = ok (some 1#u64) := by
  rw [nextNumber,ReplicaNamespace.empty]
  simp [U64.checked_add]
  decide +kernel
theorem nextGenerationCTL {c q w last} (h : History c q (w,pinned,running) last)
    {live fd initial stageFS destination after syncStage renamed syncParent good}
    (steps : AtStage live fd initial stageFS)
    {n} {xs : List Gen} (prior : Live n xs) (x : Gen) (allocated : nextNumber xs = ok (some x.1))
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
  have fresh := (nextSpec prior).2 x.1 allocated
  obtain ⟨_,base,covers,unique⟩ := baselineFacts prior tails distinct
  exact listingCTL h steps prior x fresh five policy next run attrs decode inner listed
    rows base covers unique order outside atomic evidence

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
