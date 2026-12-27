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

def digitName (i : Nat) : Payload := [UInt8.ofNat (48+i)]

theorem digitUnique {five : Bool} {i j : Nat} (a : i < (width five).val)
    (b : j < (width five).val) (eq : digitName i = digitName j) : i = j := by
  have bound : (width five).val ≤ 5 := by cases five <;> decide
  simp [digitName] at eq
  have h := congrArg UInt8.toNat eq
  simp at h
  omega

def manifestEntries (five : Bool) (row : Nat → ReplicaSize.Row) (keep : Nat → Bool) : Contents :=
  ((List.range (width five).val).filter keep).map fun i => (digitName i,row i)

theorem sparseLookup {five : Bool} {row : Nat → ReplicaSize.Row} {keep : Nat → Bool}
    {files extra : Contents}
    (layout : files.Perm (manifestEntries five row keep ++ extra))
    (missing : ∀ i, i < (width five).val → keep i = false → row i = (none,none))
    (apart : ∀ f ∈ extra, ∀ i, i < (width five).val → f.1 ≠ digitName i)
    (i : Nat) (hi : i < (width five).val) : slotRow files i = row i := by
  unfold slotRow
  split
  next file h =>
    have mem := layout.mem_iff.mp (List.mem_of_find?_eq_some h)
    have eq : file.1 = digitName i := by
      have hit := List.find?_some h
      exact eq_of_beq hit
    rcases List.mem_append.mp mem with m | m
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp m
      have same := digitUnique (List.mem_range.mp (List.mem_filter.mp hj).1) hi eq
      exact congrArg row same
    · exact False.elim (apart file m i hi eq)
  next h =>
    by_cases present : keep i = true
    · have mem : (digitName i,row i) ∈ files := by
        apply layout.mem_iff.mpr
        exact List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_filter.mpr
          ⟨List.mem_range.mpr hi,present⟩,rfl⟩)
      have no := List.find?_eq_none.mp h _ mem
      simp [digitName] at no
    · exact (missing i hi (by simpa using present)).symm

theorem sparseRows {disk base five} (o : Observation disk base five)
    (v : View) (current : Identity → Contents) (id : Identity)
    {keep : Nat → Bool} {extra : Contents}
    (layout : (current id).Perm (manifestEntries five
      (observedRows o.fs (fun i => base+i) o.fault) keep ++ extra))
    (missing : ∀ i, i < (width five).val → keep i = false →
      observedRows o.fs (fun j => base+j) o.fault i = (none,none))
    (apart : ∀ f ∈ extra, ∀ i, i < (width five).val → f.1 ≠ digitName i) :
    (materialize v current five).slots id = o.rows := by
  apply List.map_congr_left
  intro i hi
  exact sparseLookup layout missing apart i (List.mem_range.mp hi)

def storedRow {disk base five} (o : Observation disk base five) (i : Nat) : ReplicaSize.Row :=
  if base+i ∈ o.fs.bad then o.fault i else
    let file := o.fs.stored (base+i)
    (file.map fileSize,file)

def numbered {disk base five} (o : Observation disk base five) : Contents :=
  manifestEntries five (storedRow o) (fun i => decide (storedRow o i ≠ (none,none)))

theorem fromStored {disk base five} (o : Observation disk base five)
    (v : View) (current : Identity → Contents) (id : Identity) {extra : Contents}
    (layout : (current id).Perm (numbered o ++ extra))
    (long : ∀ f ∈ extra, 1 < f.1.length) :
    (materialize v current five).slots id = o.rows := by
  have eq : storedRow o = observedRows o.fs (fun i => base+i) o.fault := by
    funext i
    by_cases bad : base+i ∈ o.fs.bad
    · simp [storedRow,observedRows,bad]
    · simp [storedRow,observedRows,bad,o.fs.stable _ bad]
  unfold numbered at layout
  rw [eq] at layout
  apply sparseRows o v current id layout
  · intro i _ h
    simpa using h
  · intro f hf i _ he
    have h := long f hf
    simp [he,digitName] at h
theorem numberedRecovery {s : WholeState} {w phase side last attrs decode}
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
    {extra : Contents} (layout : (current id).Perm (numbered o ++ extra))
    (long : ∀ f ∈ extra, 1 < f.1.length) :
    let es := (probes.filter keepProbe).map normalizeProbe
    let v := MigrationCTL.version w side
    objectId x = fresh ∧ id ≠ fresh ∧
    checked before (stageWrite (materialize
      (reserve baseView (key held) fresh (HeldRoot.probes (xs.take 32))) current s.current.2.1) fresh data) (key held) (key locked) es s.digest decode v.number = ok (some (attrs side,v)) ∧
    v.value.Valid ∧ Above v last ∧ AG engine (w,phase,recovered side) (guarantee engine last) := by
  exact allocatedRecovery head safe walk metadata o current x scan noInsert data path lock
    checks fresh xs t handle stat lookup (fromStored o baseView current id layout long)

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
