import ReplicaHiddenMask
import ReplicaFolderMedia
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

def changeRow (rows : Nat → ReplicaSize.Row) (file : Payload × ReplicaSize.Row) :=
  match file.1 with
  | [c] => if 48 ≤ c.toNat ∧ c.toNat ≤ 52 then (file.1,rows (c.toNat - 48)) else file
  | _ => file

theorem unchangedName (rows : Nat → ReplicaSize.Row) (file : Payload × ReplicaSize.Row) :
    (changeRow rows file).1 = file.1 := by
  unfold changeRow
  split <;> first | rfl | split <;> rfl

theorem stableParts (rows : Nat → ReplicaSize.Row) (keys : List PartKey)
    (read : PartKey → ReplicaSize.Row) :
    (partFiles keys read).map (changeRow rows) = partFiles keys read := by
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
  intro f hf
  have long := partLengths _ f hf
  unfold changeRow
  split
  next c eq => simp [eq] at long
  next => rfl

theorem changeManifest (folder : Folder) (five : Bool) (rows : Nat → ReplicaSize.Row) :
    (manifestFiles folder five).map (changeRow rows) =
      manifestFiles {folder with manifest := rows} five := by
  unfold manifestFiles
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  have small := List.mem_range.mp hi
  have wide : (width five).val ≤ 5 := by cases five <;> decide
  have num : (UInt8.ofNat (48+i)).toNat = 48+i := by simp; omega
  simp only [Function.comp_apply,decimalSlot small,digitName,changeRow,num]
  rw [ite_eq_left (by omega),Nat.add_sub_cancel_left]

theorem changedFolder (folder : Folder) (path : Nat → Nat → Nat) (fs : Inodes)
    (five : Bool) (count : Nat) (damage : PartKey → ReplicaSize.Row)
    (rows : Nat → ReplicaSize.Row) :
    (folderFiles folder path fs five count damage).map (changeRow rows) =
      folderFiles {folder with manifest := rows} path fs five count damage := by
  rw [folderFiles,folderFiles,List.map_append,stableParts,changeManifest]
  rfl

def revote (r : NamedRound) (rows : Nat → ReplicaSize.Row)
    {g : Replication.Group Manifest r.plan} (v : Concrete g) : NamedRound :=
  ⟨r.head,r.bytes,r.store,r.files.map (changeRow rows),r.plan,g,v⟩

theorem readyRevote {diff r} (h : Ready diff r) (rows : Nat → ReplicaSize.Row)
    {g : Replication.Group Manifest r.plan} (v : Concrete g) (widthEq : v.five = r.store.five) :
    Ready diff (revote r rows v) := by
  obtain ⟨s,os,rs,m,extra,w,current,eq,_,trace,writes,keep,dir⟩ := h
  refine ⟨s,os,rs,m,extra.map (changeRow rows),w,current,eq,widthEq,trace,writes,keep,
    ?_,?_,dir.valid⟩
  · have order := dir.layout.map (changeRow rows)
    rw [List.map_append,stableParts] at order
    exact order
  · intro f hf
    obtain ⟨old,mem,rfl⟩ := List.mem_map.mp hf
    rw [unchangedName]
    exact dir.short old mem

theorem completeRevote {diff r next} (step : CompletedRound diff r next)
    (rows : Nat → ReplicaSize.Row) {g : Replication.Group Manifest next.plan}
    (v : Concrete g) (widthEq : v.five = next.store.five) :
    CompletedRound diff r (revote next rows v) := by
  cases step with
  | @finish ghost p xs _ read stage inc limit policy planEq live b start final fs folder
      steps stored reads names budget damage filesEq =>
    refine CompletedRound.finish ghost read stage inc limit widthEq planEq (b := b)
      (folder := {folder with manifest := rows}) steps stored reads names budget damage ?_
    exact (congrArg (List.map (changeRow rows)) filesEq).trans (changedFolder _ _ _ _ _ _ _)

theorem crashRevote {diff xs r last} (hist : CrashRounds diff xs r last)
    (rows : Nat → ReplicaSize.Row) {g : Replication.Group Manifest r.plan}
    (v : Concrete g) (widthEq : v.five = r.store.five) :
    CrashRounds diff xs (revote r rows v) last := by
  induction hist with
  | initial start cache uniform => exact .initial (readyRevote start rows v widthEq) cache uniform
  | @reboot xs r last x other good result state kept removed after past alloc policy run pick ih =>
    generalize vis : firstVisible kept result = visible at pick
    cases pick with
    | hidden =>
      apply CrashRounds.reboot (removed := removed) (ih v widthEq) alloc policy run
      rw [vis]
      exact .hidden
    | shown link done =>
      apply CrashRounds.reboot (removed := removed) past alloc policy run
      rw [vis]
      exact .shown link (completeRevote done rows v widthEq)


def withManifest (base : PartBacking) (rows : Nat → ReplicaSize.Row) : PartBacking :=
  { base with folder := {base.folder with manifest := rows} }

theorem commuteVote (base : PartBacking) (r : NamedRound) (rows : Nat → ReplicaSize.Row)
    {g : Replication.Group Manifest r.plan} (v : Concrete g) (bad : List Nat)
    (damage : PartKey → ReplicaSize.Row) :
    observeRound (withManifest base rows) (revote r rows v) bad damage =
      revote (observeRound base r bad damage) rows v := by
  unfold observeRound revote
  simp only [changedFolder]
  rfl

theorem refreshRevote {diff xs r last base} (h : Refreshable diff xs r last base)
    (rows : Nat → ReplicaSize.Row) {g : Replication.Group Manifest r.plan}
    (v : Concrete g) (widthEq : v.five = r.store.five) :
    Refreshable diff xs (revote r rows v) last (withManifest base rows) := by
  constructor
  · obtain ⟨bad,damage,budget,eq⟩ := h.1
    refine ⟨bad,damage,budget,?_⟩
    rw [commuteVote]
    have files := congrArg NamedRound.files eq
    unfold revote
    simp only [files]
    rfl
  · intro bad damage budget
    rw [commuteVote]
    exact crashRevote (h.2 bad damage budget) rows v widthEq

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
