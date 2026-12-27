import ReplicaSourceUnion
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

variable {live : Nat → Prop} {d : Storage}

theorem targetOccupied {b : Blocks live d.five} {fresh p os n xs s u}
    (steps : PartSteps b.toPartPaths d fresh p os n xs s u)
    (reads : InitialReads (d := d) b s.bytes fresh p os n xs)
    {j i} (lo : n ≤ j) (hi : j < n+xs.length) (slot : i < (width d.five).val)
    {obj} (path : u.names (b.name j i) = some obj) : u.bytes obj.id ≠ none := by
  induction steps with
  | nil => simp at hi; omega
  | @cons n x xs s t u hn hx one rest ih =>
    rw [InitialReads] at reads
    simp only [List.length_cons] at hi
    by_cases eq : j = n
    · subst j
      have hit := blockTarget one rest i slot
      rw [path,Option.map_some,Option.some.injEq] at hit
      obtain ⟨_,placed,_⟩ := blockPlacement (fs := saved u.bytes) one rest rfl (reads.1 hn hx)
      rw [hit]
      apply placedOccupied placed
      · intro k _ hk
        rw [List.length_map,List.length_range] at hk
        exact orderedAccepted one rfl (by omega) hk
      · exact List.mem_map.mpr ⟨i,List.mem_range.mpr slot,rfl⟩
    · apply ih _ (by omega) (by omega) path
      have unchanged : ∀ k, k < b.floor → t.bytes k = s.bytes k := by
        intro k hk
        apply freshOutside one
        intro r _ _
        change k ≠ b.fresh n r
        simp only [b.offsets]
        omega
      clear ih path lo hi eq rest one
      have transport : ∀ m ys, InitialReads (d := d) b s.bytes fresh p os m ys →
          InitialReads (d := d) b t.bytes fresh p os m ys := by
        intro m ys
        induction ys generalizing m with
        | nil => intro; trivial
        | cons y ys tail =>
          intro read
          rw [InitialReads] at read ⊢
          refine ⟨fun h g k hk linked => ?_,tail _ read.2⟩
          rw [unchanged _ (b.below m k hk)]
          exact read.1 h g k hk linked
      exact transport _ _ reads.2

def priorView (fs : Inodes) (initial : Nat → Item) (limit : Nat)
    (keep : Protects (fun k => k < limit) initial fs) : Inodes where
  bad := fs.bad
  stored := initial
  observed k := if k < limit ∧ initial k ≠ none then fs.observed k else initial k
  stable k good := by
    split
    next h => exact (fs.stable k good).trans (keep k h.1 h.2)
    next => rfl

theorem priorTrace {b : Blocks live d.five} {fresh p os initial final image} {xs : List DiskEdit}
    {fs : Inodes} (items : xs.map toEdit = entries image)
    (steps : PartSteps b.toPartPaths d fresh p os 0 xs (beginStage initial) final)
    (reads : InitialReads (d := d) b initial fresh p os 0 xs)
    (observed : ∀ j, j < xs.length → (d.observed j).val = resolveParts (d := d) fs b final j)
    (keep : Protects (fun k => k < b.floor + 5*xs.length) final.bytes fs)
    (budget : 2 * fs.bad.length < (width d.five).val) :
    WrittenTrace d fresh image (originsAt fresh p os 0 xs) := by
  refine ⟨live,b,p,os,xs,beginStage initial,final,priorView fs final.bytes _ keep,
    items,rfl,steps,rfl,reads,?_,budget⟩
  intro j hj
  rw [observed j hj]
  unfold resolveParts
  apply List.map_congr_left
  intro i hi
  cases path : final.names (b.name j i) with
  | none => rfl
  | some obj =>
    have occ := targetOccupied steps reads (Nat.zero_le j) (by omega) (List.mem_range.mp hi) path
    have bound := partsBelow steps (by simp [BelowNames,beginStage]) _ _ path
    simp only [Nat.zero_add] at bound
    simp [priorView,bound,occ]

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
