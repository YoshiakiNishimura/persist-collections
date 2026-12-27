import ReplicaHiddenRound
import ReplicaNamedCrash
import ReplicaPrivateRetry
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

structure PartBacking where
  folder : Folder
  path : Nat → Nat → Nat
  bytes : Nat → ReplicaVote.Item

def snapshotOf (base : PartBacking) (bad : List Nat) : Inodes :=
  ⟨bad,base.bytes,base.bytes,fun _ _ => rfl⟩

def withinBudget (base : PartBacking) (r : NamedRound) (bad : List Nat) :=
  ∀ i, i < r.plan.parts.length →
    2 * ((blockRow r.store.five base.folder.parts base.path i).map
      (snapshotOf base bad).mark).count true < (width r.store.five).val

def observeRound (base : PartBacking) (r : NamedRound) (bad : List Nat)
    (damage : PartKey → ReplicaSize.Row) : NamedRound :=
  { r with files := folderFiles base.folder base.path (snapshotOf base bad) r.store.five r.plan.parts.length damage }

def backs (base : PartBacking) (r : NamedRound) :=
  ∃ bad damage, withinBudget base r bad ∧ observeRound base r bad damage = r

theorem snapshotResponse (folder : Folder) (path : Nat → Nat → Nat) (fs : Inodes)
    (damage : PartKey → ReplicaSize.Row) :
    folderResponse folder path (snapshotOf ⟨folder,path,fs.stored⟩ fs.bad) damage =
      folderResponse folder path fs damage := by
  funext k
  unfold folderResponse
  cases folder.parts (path k.1 k.2) with
  | none => rfl
  | some file =>
    by_cases bad : file.id ∈ fs.bad
    · simp [snapshotOf,observedRows,bad]
    · simp [snapshotOf,observedRows,bad,fs.stable _ bad]

inductive BuiltAt (r : NamedRound) : PartBacking → Prop where
  | build {live : Nat → Prop} (b : Blocks live r.store.five)
      {p os xs start final folder}
      (steps : PartSteps b.toPartPaths r.store r.head p os 0 xs start final)
      (eq : r.plan = writtenPlan r.store r.bytes (originsAt r.head p os 0 xs) xs)
      (names : final.names = Folder.parts folder) :
      BuiltAt r ⟨folder,b.name,final.bytes⟩

theorem physicalBacking {diff r next}
    (edge : CompletedRound diff r next) :
    ∃ base, BuiltAt next base ∧ backs base next ∧ ∀ bad damage, withinBudget base next bad →
      CompletedRound diff r (observeRound base next bad damage) := by
  cases edge with
  | @finish ghost p xs _ read stage inc limit policy planEq live b start final fs folder
      steps stored reads names budget damage filesEq =>
    have count : next.plan.parts.length = xs.length := by
      rw [planEq,writtenPlan]
      have len : (originsAt next.head p (r.plan.parts.map Descriptor.origin) 0 xs).length =
          xs.length := by
        obtain ⟨rows,write⟩ := writesFromSteps steps
        rw [← (writeShape write).2,List.length_map,(writeShape write).1,List.length_map]
      simp [len]
    let base : PartBacking := ⟨folder,b.name,fs.stored⟩
    refine ⟨base,?_,⟨fs.bad,damage,?_,?_⟩,?_⟩
    · unfold base
      rw [stored]
      exact .build b steps planEq names
    · intro i hi
      rw [count] at hi
      have small := budget i hi
      rw [names] at small
      exact small
    · unfold observeRound
      rw [count]
      have same : folderFiles folder b.name (snapshotOf base fs.bad) next.store.five xs.length damage =
          next.files := by
        rw [filesEq,folderFiles,folderFiles,snapshotResponse]
      rw [show base.folder = folder from rfl,show base.path = b.name from rfl,same]
    · intro bad fail bound
      refine CompletedRound.finish ghost read stage inc limit policy ?_ (b := b)
        (fs := snapshotOf base bad) steps stored reads names ?_ fail ?_
      · exact planEq
      · intro i hi
        rw [names]
        exact bound i (by rwa [count])
      · simp only [observeRound,count]; rfl

theorem backingOfStep {diff r next}
    (edge : CompletedRound diff r next) :
    ∃ base, backs base next ∧ ∀ bad damage, withinBudget base next bad →
      CompletedRound diff r (observeRound base next bad damage) := by
  obtain ⟨base,_,facts⟩ := physicalBacking edge
  exact ⟨base,facts⟩

def Refreshable (diff : Bool) (xs : List Gen) (r : NamedRound) (last : Nat)
    (base : PartBacking) :=
  backs base r ∧ ∀ bad damage, withinBudget base r bad →
    CrashRounds diff xs (observeRound base r bad damage) last

theorem visibleBacking {diff xs r last x other good result state kept next}
    (past : CrashRounds diff xs r last)
    (alloc : cachedNext (roundGen diff r) false = some x.1)
    (policy : x.2.1 = r.store.five)
    (run : replica.publish (cacheBarriers x other good) (roundGen diff r,false) r.store.five =
      ok (result,state))
    (visible : firstVisible kept result = true)
    (link : roundGen diff next = x) (done : CompletedRound diff r next) (removed : Bool) :
    ∃ base, Refreshable diff (cacheCut xs r.head.val x kept removed result).2 next
      (acknowledged last x result) base := by
  obtain ⟨base,back,renew⟩ := backingOfStep done
  refine ⟨base,back,?_⟩
  intro bad damage budget
  apply CrashRounds.reboot past alloc policy run
  rw [visible]
  exact .shown link (renew bad damage budget)

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
