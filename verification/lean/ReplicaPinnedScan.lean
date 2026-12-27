import ReplicaAcquireProbe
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
open MigrationCTL.Phase


def keepName (bs : Option Payload) : Bool :=
  decide (bs ≠ some [46] ∧ bs ≠ some [46,46])

def dirents (xs : List Gen) (tails : List String) : List RawEntry :=
  (some [46],true) :: (some [46,46],true) :: baseline xs tails

theorem filterDirents (xs : List Gen) (tails : List String) :
    (dirents xs tails).filter (fun e => keepName e.1) = baseline xs tails := by
  have kept : ∀ e ∈ baseline xs tails, keepName e.1 = true := by
    intro e mem
    simp only [baseline,List.mem_cons,List.mem_append,List.mem_map] at mem
    rcases mem with rfl | ⟨t,_,rfl⟩ | ⟨g,_,rfl⟩
    · decide +kernel
    · rw [stageBytes]
      simp [keepName,privatePrefix]
    · simp [keepName,namedDir,ReplicaName.name,fixed]
  exact List.filter_eq_self.mpr kept

def keepProbe (p : ProbeInput) := keepName p.1

def MatchesDirent (p : ProbeInput) (e : RawEntry) :=
  p.1 = e.1 ∧ (keepName e.1 = true → MatchesProbe p e)

theorem filterProbes {ps rows} (paired : List.Forall₂ MatchesDirent ps rows) :
    List.Forall₂ MatchesProbe (ps.filter keepProbe) (rows.filter (fun e => keepName e.1)) := by
  induction paired with
  | nil => exact .nil
  | @cons p row ps rows h _ ih =>
    rw [List.filter_cons,List.filter_cons,keepProbe,h.1]
    split
    · exact .cons (h.2 (by assumption)) ih
    · exact ih


open ReplicaDecimal

theorem pinnedScanRead {s : WholeState} {w phase side last attrs decode}
    (head : s.Valid)
    (safe : SafeOpen s.entries s.disk s.base s.current.2.1 s.digest w phase side last attrs decode)
    {tails listing probes} (walk : DirectoryWalk (dirents s.entries tails) listing [])
    (metadata : List.Forall₂ MatchesDirent probes listing)
    (o : Observation s.disk s.base s.current.2.1) :
    let es := (probes.filter keepProbe).map normalizeProbe
    let v := MigrationCTL.version w side
    replica.try_newest decimalProducer ⟨es,none,∅⟩ = ok (.Ok (some s.current)) ∧
    createPermitted es = ok false ∧
    decodeWhole es o.rows s.digest decode v.number = ok (some (attrs side,v)) ∧
    v.value.Valid ∧ Above v last ∧ AG engine (w,phase,recovered side) (guarantee engine last) := by
  have perm := (DirectoryWalk.complete.mp walk).filter (fun e => keepName e.1)
  rw [filterDirents] at perm
  exact acquireProbeRead head safe (DirectoryWalk.complete.mpr perm) (filterProbes metadata) o

theorem pinnedScanError {input : ProbeInput} {code : Nat}
    (kept : keepProbe input = true)
    (bad : (metadataProbe input.1 input.2).2 = .error code) (front rest : List ProbeInput)
    (rows : List ReplicaSize.Row) (f : PairDigest) (kind : UnitKind) :
    let es := ((front ++ input::rest).filter keepProbe).map normalizeProbe
    replica.try_newest decimalProducer ⟨es,none,∅⟩ = ok (.Err 0) ∧
    createPermitted es = ok false ∧ openWhole es rows f = ok none ∧
    planAfterOpen es rows f kind = ok none := by
  rw [List.filter_append,List.filter_cons,ite_eq_left kept]
  exact acquireProbeError bad _ _ rows f kind

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
