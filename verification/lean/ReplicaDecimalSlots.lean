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

def slotBytes (i : Nat) : Payload := (toString i).toByteArray.data.toList

theorem decimalSlot {five : Bool} {i : Nat} (hi : i < (width five).val) :
    slotBytes i = digitName i := by
  have h : (width five).val ≤ 5 := by cases five <;> decide
  have all : ∀ k : Fin 5, slotBytes k.val = digitName k.val := by decide
  exact all ⟨i,by omega⟩

def partBytes (i j : Nat) : Payload :=
  ("part-" ++ toString i ++ "-" ++ toString j).toByteArray.data.toList

theorem partLong (i j : Nat) : 1 < (partBytes i j).length := by
  simp only [partBytes,String.toByteArray_append,ByteArray.data_append,Array.toList_append,List.length_append]
  have h : "part-".toByteArray.data.toList.length = 5 := by decide
  omega

def decimalEntries {disk base five} (o : Observation disk base five) : Contents :=
  ((List.range (width five).val).filter fun i => decide (storedRow o i ≠ (none,none))).map
    fun i => (slotBytes i,storedRow o i)

theorem decimalEntriesEq {disk base five} (o : Observation disk base five) :
    decimalEntries o = numbered o := by
  apply List.map_congr_left
  intro i hi
  rw [decimalSlot (List.mem_range.mp (List.mem_filter.mp hi).1)]

def partEntries (parts : List (Nat × Nat × ReplicaSize.Row)) : Contents :=
  parts.map fun p => (partBytes p.1 p.2.1,p.2.2)

theorem partLengths (parts : List (Nat × Nat × ReplicaSize.Row)) :
    ∀ f ∈ partEntries parts, 1 < f.1.length := by
  intro f hf
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hf
  exact partLong _ _

def directSlots (files : Contents) (five : Bool) : List ReplicaSize.Row :=
  (List.range (width five).val).map fun i =>
    match files.find? (fun f => f.1 == slotBytes i) with
    | some f => f.2
    | none => (none,none)

theorem directEq (files : Contents) (five : Bool) :
    directSlots files five = (List.range (width five).val).map (slotRow files) := by
  apply List.map_congr_left
  intro i hi
  simp only [decimalSlot (List.mem_range.mp hi),slotRow,digitName]
  cases files.find? (fun f => f.1 == [UInt8.ofNat (48+i)]) <;> rfl

def directView (v : View) (current : Identity → Contents) (five : Bool) : View :=
  { v with slots := fun id => directSlots (current id) five }

theorem viewEq (v : View) (current : Identity → Contents) (five : Bool) :
    directView v current five = materialize v current five := by
  simp only [directView,directEq,materialize]

theorem decimalRecovery {s : WholeState} {w phase side last attrs decode}
    (head : s.Valid)
    (safe : SafeOpen s.entries s.disk s.base s.current.2.1 s.digest w phase side last attrs decode)
    {tails listing probes} (walk : DirectoryWalk (dirents s.entries tails) listing [])
    (metadata : List.Forall₂ MatchesDirent probes listing)
    (o : Observation s.disk s.base s.current.2.1)
    {before baseView : View} {files : Identity → Contents} (current : Identity → Contents) (x : StageSample)
    (scan : DirectoryWalk (listed (files (objectId x))) (sampled x) [])
    (noInsert : current (objectId x) ⊆ files (objectId x)) (data : List ReplicaSize.Row) {held named locked entry : StatId} {id : Identity}
    (path : before.path = some (key named))
    (lock : before.lockEntry (key held) = some (key entry))
    (checks : rootChecks held named locked entry = ok true)
    (fresh : Identity) (xs : List Attempt) (t : Payload)
    (handle : (acquire baseView (key held) fresh xs (fun _ => decide (x.check = ok true))).2 = some t)
    (stat : (reserve baseView (key held) fresh (HeldRoot.probes (xs.take 32))).generationDir
      (key held) (privateKey t) = some (x.namedDev.val,x.namedIno.val))
    (lookup : baseView.generationDir (key held) (ReplicaName.name s.current) = some id)
    (parts : List (Nat × Nat × ReplicaSize.Row))
    (layout : (current id).Perm (decimalEntries o ++ partEntries parts)) :
    let es := (probes.filter keepProbe).map normalizeProbe
    let v := MigrationCTL.version w side
    objectId x = fresh ∧ id ≠ fresh ∧
    checked before (stageWrite (directView
      (reserve baseView (key held) fresh (HeldRoot.probes (xs.take 32))) current s.current.2.1) fresh data) (key held) (key locked) es s.digest decode v.number = ok (some (attrs side,v)) ∧
    v.value.Valid ∧ Above v last ∧ AG engine (w,phase,recovered side) (guarantee engine last) := by
  rw [decimalEntriesEq] at layout
  simp only [viewEq]
  exact numberedRecovery head safe walk metadata o current x scan noInsert data path lock
    checks fresh xs t handle stat lookup layout (partLengths parts)


-- Optional projection of a name walk. Direct opens do not enumerate this directory.
def responses (read : Payload → ReplicaSize.Row) (names : List Payload) : Contents :=
  names.map fun n => (n,read n)

theorem layoutOfWalk {expected : Contents} {names : List Payload}
    (walk : names.Perm (expected.map Prod.fst)) (read : Payload → ReplicaSize.Row)
    (faithful : ∀ f ∈ expected, read f.1 = f.2) :
    (responses read names).Perm expected := by
  have order := walk.map (fun n => (n,read n))
  rw [List.map_map] at order
  have eq : expected.map ((fun n => (n,read n)) ∘ Prod.fst) = expected := by
    exact List.map_congr_left (g := id) (fun f hf => by simp [faithful f hf]) |>.trans (List.map_id expected)
  rwa [eq] at order

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
