import ReplicaPermutation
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

open MigrationCTL.Phase

/-- The first component counts file_type calls for this entry. -/
def metadataProbe (bs : Option Payload) (stat : Unit → Except Nat Bool) :
    Nat × Except Nat RawEntry :=
  match bs with
  | none => (0,.error 0)
  | some name =>
    if name = lockBytes ∨ name.take 9 = privatePrefix then (0,.ok (some name,false))
    else (1, (stat ()).map fun dir => (some name,dir))

theorem probeSkip (bs : Payload) (stat : Unit → Except Nat Bool)
    (skip : bs = lockBytes ∨ bs.take 9 = privatePrefix) (s : DirectoryCursor) :
    metadataProbe (some bs) stat = (0,.ok (some bs,false)) ∧
    produce (some bs,false) s = ok (some (.Ok none),s) := by
  refine ⟨by simp [metadataProbe,skip],?_⟩
  rcases skip with rfl|temp
  · simp [produce,replica.classify]
  · simp [produce,temp,replica.classify]

theorem probeError (bs : Payload) (stat : Unit → Except Nat Bool) (code : Nat)
    (required : ¬(bs = lockBytes ∨ bs.take 9 = privatePrefix))
    (failed : stat () = .error code) :
    metadataProbe (some bs) stat = (1,.error code) := by
  simp [metadataProbe,required,failed,Except.map]

abbrev ProbeInput := Option Payload × (Unit → Except Nat Bool)

def normalizeProbe (input : ProbeInput) : RawEntry :=
  match (metadataProbe input.1 input.2).2 with
  | .ok row => row
  | .error _ => (none,false)

theorem probeRejected {input : ProbeInput} {code : Nat}
    (bad : (metadataProbe input.1 input.2).2 = .error code) (front rest : List ProbeInput) :
    readDirectory ((front ++ input::rest).map normalizeProbe) = ok (.Err 0) := by
  have fail : classifyRaw (normalizeProbe input) = none := by
    simp [normalizeProbe,bad,classifyRaw]
  rw [directoryResult,eventsStream,List.map_append,List.map_cons,streamReject fail]
  rfl

theorem probeValid (input : ProbeInput) (dir : Bool)
    (success : input.2 () = .ok dir) :
    classifyRaw (normalizeProbe input) = classifyRaw (input.1,dir) := by
  rcases input with ⟨_|bs,stat⟩
  · rfl
  change stat () = .ok dir at success
  by_cases lock : bs = lockBytes
  · subst bs; simp [normalizeProbe,metadataProbe,classifyRaw]
  by_cases temp : bs.take 9 = privatePrefix
  · simp [normalizeProbe,metadataProbe,classifyRaw,temp]
  simp [normalizeProbe,metadataProbe,lock,temp,success,Except.map]

def MatchesProbe (p : ProbeInput) (row : RawEntry) : Prop :=
  p.1 = row.1 ∧ ∀ bs, p.1 = some bs →
    ¬(bs = lockBytes ∨ bs.take 9 = privatePrefix) → p.2 () = .ok row.2

theorem probeClassifies {p row} (matchesRow : MatchesProbe p row) :
    classifyRaw (normalizeProbe p) = classifyRaw row := by
  rcases p with ⟨bs,stat⟩
  rcases row with ⟨name,dir⟩
  obtain ⟨eq,okStat⟩ := matchesRow
  change bs = name at eq
  subst name
  cases bs with
  | none => rfl
  | some bs =>
    by_cases skip : bs = lockBytes ∨ bs.take 9 = privatePrefix
    · rcases skip with rfl|temp
      · simp [normalizeProbe,metadataProbe,classifyRaw]
      · simp [normalizeProbe,metadataProbe,classifyRaw,temp]
    exact probeValid _ dir (okStat bs rfl skip)

theorem probeDirectory {ps rows} (matchRows : List.Forall₂ MatchesProbe ps rows) :
    readDirectory (ps.map normalizeProbe) = readDirectory rows := by
  have eq : (ps.map normalizeProbe).mapM classifyRaw = rows.mapM classifyRaw := by
    induction matchRows with
    | nil => rfl
    | cons h _ ih => rw [List.map_cons,List.mapM_cons,List.mapM_cons,probeClassifies h,ih]
  rw [directoryResult,directoryResult,eventsStream,eventsStream,streamFold,streamFold,eq]

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
