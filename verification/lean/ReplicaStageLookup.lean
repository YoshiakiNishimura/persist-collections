import ReplicaStatBridge
import ReplicaStatKernel
import ReplicaMetadata
import ReplicaLatchStep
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

abbrev Contents := List (Payload × ReplicaSize.Row)

-- The cursor flag here tags navigation entries, not file type. Regular
-- names include all other directory entries even if stat or read fails.
def listed (files : Contents) : List RawEntry :=
  (some [46],true) :: (some [46,46],true) ::
    files.map (fun file => (some file.1,false))

def sampled (x : StageSample) : List RawEntry :=
  x.entries.map fun b => (some (raw b.val),decide (keepName (some (raw b.val)) = false))

def slotRow (files : Contents) (i : Nat) : ReplicaSize.Row :=
  match files.find? (fun file => file.1 == [UInt8.ofNat (48+i)]) with
  | some file => file.2
  | none => (none,none)

def materialize (v : View) (files : Identity → Contents) (five : Bool) : View :=
  { v with slots := fun id => (List.range (width five).val).map (slotRow (files id)) }

theorem noFiles {x : StageSample} {files : Contents}
    (walk : DirectoryWalk (listed files) (sampled x) [])
    (empty : realNames x.entries = []) : files = [] := by
  have perm := (DirectoryWalk.complete.mp walk).filter (fun row => !row.2)
  have clean : (sampled x).filter (fun row => !row.2) = [] := by
    rw [List.filter_eq_nil_iff]
    intro row mem
    obtain ⟨b,h,rfl⟩ := List.mem_map.mp mem
    have skipped := List.filter_eq_nil_iff.mp empty b h
    simpa using skipped
  rw [clean] at perm
  have len := perm.length_eq
  cases files with
  | nil => rfl
  | cons => simp [listed] at len

theorem vacantFromWalk {x : StageSample} {files : Identity → Contents}
    (walk : DirectoryWalk (listed (files (objectId x))) (sampled x) [])
    (current : Identity → Contents)
    (noInsert : current (objectId x) ⊆ files (objectId x))
    (v : View) (five : Bool) (empty : realNames x.entries = []) :
    vacant (materialize v current five) (objectId x) := by
  intro row mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  rw [noFiles walk empty] at noInsert
  have clear : current (objectId x) = [] := by simpa using noInsert
  simp [slotRow,clear]


-- None denotes an iterator error, including one after the last visible name.
def stageScan : List (Option Buffer) → Result Bool
  | [] => ok true
  | none::_ => ok false
  | some b::rest => do
    let skip ← replica.navigation_entry b
    if skip then stageScan rest else ok false

theorem scanError (front back : List (Option Buffer)) :
    stageScan (front ++ none::back) = ok false := by
  induction front with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | none => rfl
    | some x => simp [stageScan,navigationKernel,ih]

theorem stageScanEq (xs : List Buffer) :
    stageScan (xs.map some) = onlyDots xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih => simp [stageScan,onlyDots,ih]

theorem lookupRecovery {s : WholeState} {w phase side last attrs decode}
    (head : s.Valid)
    (safe : SafeOpen s.entries s.disk s.base s.current.2.1 s.digest w phase side last attrs decode)
    {tails listing probes} (walk : DirectoryWalk (dirents s.entries tails) listing [])
    (metadata : List.Forall₂ MatchesDirent probes listing)
    (o : Observation s.disk s.base s.current.2.1)
    {before baseView : View} {files : Identity → Contents} (current : Identity → Contents) (x : StageSample) (passed : x.check = ok true)
    (scan : DirectoryWalk (listed (files (objectId x))) (sampled x) [])
    (noInsert : current (objectId x) ⊆ files (objectId x)) (data : List ReplicaSize.Row) {root guard id : Identity} (valid : verified before root guard)
    (lookup : baseView.generationDir root (ReplicaName.name s.current) = some id)
    (rows : (materialize baseView current s.current.2.1).slots id = o.rows) :
    let es := (probes.filter keepProbe).map normalizeProbe
    let v := MigrationCTL.version w side
    checked before (stageWrite (materialize baseView current s.current.2.1) (objectId x) data) root guard es s.digest decode v.number = ok (some (attrs side,v)) ∧
    v.value.Valid ∧ Above v last ∧ AG engine (w,phase,recovered side) (guarantee engine last) := by
  exact extractedStageRecovery head safe walk metadata o x passed
    (vacantFromWalk scan current noInsert baseView _) data valid lookup rows

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
