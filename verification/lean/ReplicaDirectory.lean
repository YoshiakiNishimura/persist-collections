import ReplicaTraceCTL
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

abbrev Children := Nat → Option Target
abbrev PublicTree := Gen → Option Children

def directoryCut (before : PublicTree) (x : Gen) (n : Nat) (staged : Children)
    (phase : MigrationCTL.Phase) (kept removed : Bool) : PublicTree :=
  if Replication.visible phase kept then
    let renamed := Function.update before x (some staged)
    if phase = .cleanup ∧ removed then
      fun y => if y.1.val = n then none else renamed y
    else renamed
  else before

def ListsTree (tree : PublicTree) (xs : List Gen) :=
  ∀ y, y ∈ xs ↔ tree y ≠ none

theorem directoryEntries {before xs} (listed : ListsTree before xs)
    (x : Gen) (n : Nat) (staged : Children) (phase : MigrationCTL.Phase) (kept removed : Bool) :
    ListsTree (directoryCut before x n staged phase kept removed)
      (cut xs x n phase kept removed) := by
  intro y
  unfold directoryCut cut
  split
  · by_cases same : y = x <;> by_cases old : y.1.val = n <;>
      split <;> simp [same,old,listed y]
  · exact listed y

theorem selectedChildren {before xs n} (prior : Live n xs) (listed : ListsTree before xs)
    (x : Gen) (fresh : x.1.val = n+1) (staged : Children)
    (phase : MigrationCTL.Phase) (kept removed : Bool) {target : Gen}
    (mem : target ∈ cut xs x n phase kept removed)
    (id : target.1.val = if Replication.visible phase kept then n+1 else n) :
    (if Replication.visible phase kept then target = x else target ∈ xs) ∧
    directoryCut before x n staged phase kept removed target =
      (if Replication.visible phase kept then some staged else before target) ∧
    directoryCut before x n staged phase kept removed target ≠ none := by
  unfold cut at mem
  unfold directoryCut
  split at mem
  next visible =>
    rw [ite_eq_left visible] at id
    have joined : target ∈ x::xs := by
      split at mem
      · exact (List.mem_filter.mp mem).1
      · exact mem
    have eq := (List.mem_cons.mp joined).resolve_right (fun h => by
      have := (ReplicaNamespace.invariant prior).2.1 target h
      omega)
    subst target
    simp [visible]
    split <;> simp [fresh]
  next hidden =>
    simp only [ite_eq_right hidden]
    exact ⟨mem,trivial,(listed _).mp mem⟩

def publicSlots {live : Nat → Prop} (d : Storage) (fs : Inodes) (b : Blocks live d.five)
    (tree : PublicTree) (target : Gen) (j : Nat) : List Item :=
  (List.range (width d.five).val).map fun i => do
    let names ← tree target
    let id ← names (b.name j i)
    fs.observed id.id

theorem publicRead {live : Nat → Prop} {d : Storage} {fs : Inodes} {b : Blocks live d.five}
    {tree : PublicTree} {target : Gen} {final : Staging}
    (lookup : tree target = some final.names) (j : Nat) :
    publicSlots d fs b tree target j = resolveParts (d := d) fs b final j := by
  simp [publicSlots,lookup,resolveParts]


def DirectoryTrace (d : Storage) (target : Gen) (tree : PublicTree)
    (children : Children) (s : ChainImage) (os : List Word) : Prop :=
  ∃ (live : Nat → Prop) (b : Blocks live d.five) (prior : PriorImage)
    (old : List Word) (xs : List DiskEdit) (start final : Staging) (fs : Inodes),
    xs.map toEdit = entries s ∧ originsAt target.1 prior old 0 xs = os ∧
    PartSteps b.toPartPaths d target.1 prior old 0 xs start final ∧
    final.names = children ∧ fs.stored = final.bytes ∧
    InitialReads (d := d) b start.bytes target.1 prior old 0 xs ∧
    (∀ j, j < xs.length → (d.observed j).val = publicSlots d fs b tree target j) ∧
    2 * fs.bad.length < (width d.five).val

theorem directoryTraceFacts {before xs n} (prior : Live n xs) (listed : ListsTree before xs)
    (x : Gen) (fresh : x.1.val = n+1) (staged : Children)
    (phase : MigrationCTL.Phase) (kept removed : Bool) {target : Gen}
    (mem : target ∈ cut xs x n phase kept removed)
    (id : target.1.val = if Replication.visible phase kept then n+1 else n)
    {children d s os}
    (origin : (if Replication.visible phase kept then some staged else before target) =
      some children)
    (trace : DirectoryTrace d target (directoryCut before x n staged phase kept removed)
      children s os) : WrittenTrace d target.1 s os := by
  obtain ⟨live,b,p,old,edits,start,final,fs,items,orig,steps,names,stored,reads,obs,budget⟩ := trace
  have lookup := (selectedChildren prior listed x fresh staged phase kept removed mem id).2.1
  rw [origin,← names] at lookup
  exact ⟨live,b,p,old,edits,start,final,fs,items,orig,steps,stored,reads,
    fun j hj => (obs j hj).trans (publicRead lookup j),budget⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
