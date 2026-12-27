import ReplicaNamedInode
import ReplicaPrivate
import ReplicaRenew
import ReplicaNamedFull
import ReplicaInode
import ReplicaNamedWriter
import ReplicaNamedChain
import ReplicaManifestCTL
import ReplicaNamedBudget
import ReplicaHistoryCTL
import ReplicaNamedRead
import ReplicaEmit
import ReplicaPartKeys
import ReplicaParts
import ReplicaDecimalSlots
import ReplicaManifestNames
import ReplicaBoundPin
import ReplicaStageRetry
import ReplicaIdentityChecks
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

variable {fs : Inodes} {d : Storage}

def stagedInodes (fs : Inodes) (t : Staging) : Inodes where
  bad := fs.bad
  stored := t.bytes
  observed := t.bytes
  stable := fun _ _ => rfl

def stagedLayout (l : LocalPlacement fs d) (t : Staging) :
    LocalPlacement (stagedInodes fs t) d where
  ids := l.ids
  size := l.size
  bound := l.bound

theorem prefixPlacement {l : LocalPlacement fs d} {live t i os es}
    (run : PrivateRun live fs.stored t)
    (protect : ∀ n, i ≤ n → n < i + es.length → ∀ k ∈ l.ids n, live k)
    (installed : installedFrames l i os es) :
    installedFrames (stagedLayout l t) i os es := by
  induction es generalizing i os with
  | nil => cases os <;> trivial
  | cons e es ih =>
    cases os with
    | nil => trivial
    | cons o os =>
      rw [List.length_cons] at protect
      rw [installedFrames] at installed ⊢
      refine ⟨?_,ih (fun n lo hi => protect n (by omega) (by omega)) installed.2⟩
      intro idx eq hx j hj good
      have limit : j < (l.ids i).length := by rwa [l.size]
      have mem : inodeAt l i j ∈ l.ids i := by
        simp only [inodeAt,List.getElem?_eq_getElem limit,Option.getD_some]
        exact List.getElem_mem _
      have unchanged := (privateInvariant run).2 _ (protect i le_rfl (by omega) _ mem)
      change _ = ok ((t.bytes (inodeAt l i j)).map _)
      rw [unchanged]
      exact installed.1 idx eq hx j hj good

theorem imageOfInodes (l : LocalPlacement fs d) (count : Nat)
    (damage : PartKey → ReplicaSize.Row) (extra : Contents)
    (short : ∀ f ∈ extra, f.1.length ≤ 1) :
    let m := inodeMedia l count damage
    DirectoryImage m (partFiles m.keys m.read ++ extra) extra := by
  refine ⟨.refl _,short,?_⟩
  intro k hk
  obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp hk
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
  have bound : (width d.five).val ≤ 5 := by cases d.five <;> decide
  exact lt_of_lt_of_le (List.mem_range.mp hj) bound

theorem previousAfterPrefix {l : LocalPlacement fs d} {live t diff head s os rs}
    (writer : Writer diff head s os)
    (writes : writeEdits d 0 os (entries s) = some rs)
    (installed : installedFrames l 0 os (entries s))
    (protect : ∀ n, n < (entries s).length → ∀ k ∈ l.ids n, live k)
    (run : PrivateRun live fs.stored t)
    (pub : StagedPlan d.five (fullPlan d.crc s os))
    (damage : PartKey → ReplicaSize.Row) (extra : Contents)
    (short : ∀ f ∈ extra, f.1.length ≤ 1) :
    let m := inodeMedia (stagedLayout l t) (entries s).length damage
    ∃ (g : Replication.Group Manifest (fullPlan d.crc s os)) (v : Concrete g),
      v.five = d.five ∧ ∀ ghost,
      readNamedFull (partFiles m.keys m.read ++ extra) ghost v head diff d =
        ok (some (raw s.current.val)) := by
  have still := prefixPlacement run (fun n _ h => protect n (by simpa using h)) installed
  have keep := retainedFrames (count := (entries s).length) (by simp) damage writes still
  obtain ⟨g,v,widthEq⟩ := renewVote pub
  exact ⟨g,v,widthEq,fun ghost => namedFullRecovery writer (fun _ _ => rfl) writes keep
    (imageOfInodes _ _ _ extra short) v ghost⟩

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
