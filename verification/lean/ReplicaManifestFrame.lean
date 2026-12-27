import ReplicaSharedMask
import ReplicaFloor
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

theorem usedBelow {live d} {b : Blocks live (Storage.five d)} {fresh p os n xs s u}
    (steps : PartSteps b.toPartPaths d fresh p os n xs s u) :
    ∀ i, n ≤ i → i < n + xs.length → ∀ j, j < (width d.five).val →
      ∀ file, u.names (b.name i j) = some file → file.id < b.floor + 5*(n+xs.length) := by
  induction steps with
  | nil => simp; intro i lo hi; omega
  | @cons n x xs s t u hn hx one rest ih =>
    simp only [List.length_cons]
    intro i lo hi j hj file hit
    by_cases eq : i = n
    · subst i
      have found := blockTarget one rest j hj
      rw [hit,Option.map_some,Option.some.injEq] at found
      rw [found,Allocation.names,pickId]
      have bound : (width d.five).val ≤ 5 := by cases d.five <;> decide
      simp only [Blocks.alloc]
      split
      · have := b.below n j hj
        omega
      · omega
    · have := ih i (by omega) (by omega) j hj file hit
      omega

def separated (base : PartBacking) (r : NamedRound) (first : Nat) :=
  ∀ i, i < r.plan.parts.length → ∀ j, j < (width r.store.five).val →
    ∀ file, base.folder.parts (base.path i j) = some file →
      file.id ∉ manifestIds first (width r.store.five).val

theorem steppedSeparation {live} {r : NamedRound} {b : Blocks live r.store.five}
    {p os xs s u} (steps : PartSteps b.toPartPaths r.store r.head p os 0 xs s u)
    (eq : r.plan = writtenPlan r.store r.bytes (originsAt r.head p os 0 xs) xs)
    {folder : Folder} (names : u.names = folder.parts) (bytes : Nat → Item) :
    separated ⟨folder,b.name,bytes⟩ r (b.floor + 5*xs.length) := by
  intro i hi j hj file hit bad
  have len : r.plan.parts.length ≤ xs.length := by
    rw [eq,writtenPlan]
    simp
  have below := usedBelow steps i (by omega) (by omega) j hj file (by rw [names]; exact hit)
  obtain ⟨k,_,idEq⟩ := List.mem_map.mp bad
  omega

def replaceDisk (base : PartBacking) (disk : Nat → Item) : PartBacking :=
  { base with bytes := disk }

theorem manifestFrame {base r first disk} (apart : separated base r first)
    (writes : ManifestWrites (manifestIds first (width r.store.five).val) base.bytes disk)
    (bad : List Nat) (damage : PartKey → ReplicaSize.Row) :
    observeRound (replaceDisk base disk) r bad damage = observeRound base r bad damage := by
  have files : folderFiles base.folder base.path (snapshotOf (replaceDisk base disk) bad)
      r.store.five r.plan.parts.length damage =
      folderFiles base.folder base.path (snapshotOf base bad) r.store.five r.plan.parts.length damage := by
    unfold folderFiles partFiles
    congr 2
    apply List.map_congr_left
    intro k hk
    obtain ⟨i,hi,mem⟩ := List.mem_flatMap.mp hk
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
    cases hit : base.folder.parts (base.path i j) with
    | none => simp [folderResponse,hit]
    | some file =>
      have stable := outsideManifest writes (apart i (List.mem_range.mp hi) j
        (List.mem_range.mp hj) file hit)
      simp [folderResponse,hit,observedRows,snapshotOf,replaceDisk,stable]; split <;> simp_all
  unfold observeRound
  simp only [replaceDisk] at files ⊢
  rw [files]

theorem manifestRefresh {diff xs r last base first disk}
    (h : Refreshable diff xs r last base) (apart : separated base r first)
    (writes : ManifestWrites (manifestIds first (width r.store.five).val) base.bytes disk) :
    Refreshable diff xs r last (replaceDisk base disk) := by
  obtain ⟨bad,damage,budget,eq⟩ := h.1
  refine ⟨⟨bad,damage,budget,(manifestFrame apart writes bad damage).trans eq⟩,?_⟩
  intro mask response limit
  rw [manifestFrame apart writes]
  exact h.2 mask response limit

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
