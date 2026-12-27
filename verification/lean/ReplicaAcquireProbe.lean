import ReplicaRootSync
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

open ReplicaDecimal

theorem acquireProbeError {input : ProbeInput} {code : Nat}
    (bad : (metadataProbe input.1 input.2).2 = .error code) (front rest : List ProbeInput)
    (rows : List ReplicaSize.Row) (f : PairDigest) (kind : UnitKind) :
    let es := (front ++ input::rest).map normalizeProbe
    replica.try_newest decimalProducer ⟨es,none,∅⟩ = ok (.Err 0) ∧
    createPermitted es = ok false ∧ openWhole es rows f = ok none ∧
    planAfterOpen es rows f kind = ok none := by
  intro es
  have failed : replica.try_newest decimalProducer ⟨es,none,∅⟩ = ok (.Err 0) := by
    rw [decimalProducerEq,kernelEq]
    exact probeRejected bad front rest
  exact ⟨failed,by simp [createPermitted,failed],by simp [openWhole,failed],
    by simp [planAfterOpen,openWhole,failed]⟩

theorem acquireProbeRead {s : WholeState} {w phase side last attrs decode}
    (head : s.Valid)
    (safe : SafeOpen s.entries s.disk s.base s.current.2.1 s.digest w phase side last attrs decode)
    {tails listing probes} (walk : DirectoryWalk (baseline s.entries tails) listing [])
    (metadata : List.Forall₂ MatchesProbe probes listing)
    (o : Observation s.disk s.base s.current.2.1) :
    let es := probes.map normalizeProbe
    let v := MigrationCTL.version w side
    replica.try_newest decimalProducer ⟨es,none,∅⟩ = ok (.Ok (some s.current)) ∧
    createPermitted es = ok false ∧
    decodeWhole es o.rows s.digest decode v.number = ok (some (attrs side,v)) ∧
    v.value.Valid ∧ Above v last ∧ AG engine (w,phase,recovered side) (guarantee engine last) := by
  intro es v
  have eq : replica.try_newest decimalProducer ⟨es,none,∅⟩ =
      replica.try_newest decimalProducer ⟨listing,none,∅⟩ := by
    rw [decimalProducerEq,kernelEq]
    exact probeDirectory metadata
  have found := eq.trans (DirectoryWalk.restart head walk o).1
  refine ⟨found,by simp [createPermitted,found],?_⟩
  unfold decodeWhole openWhole
  rw [eq]
  exact DirectoryWalk.recovered (s := s) safe walk o

-- The flag is proof history, not persistent Rust state. A successful call
-- alone never establishes a durability guarantee on a retry.
inductive AcquireAttempts (priorError : Bool) (initial : List (Option Nat)) :
    Bool → List (Option Nat) → Prop where
  | begin : AcquireAttempts priorError initial priorError initial
  | failed {t xs} (prior : AcquireAttempts priorError initial t xs) : AcquireAttempts priorError initial true xs
  | retry {t xs} (prior : AcquireAttempts priorError initial t xs) : AcquireAttempts priorError initial t xs
  | durable {xs p} (prior : AcquireAttempts priorError initial false xs) (seen : p ∈ xs) :
      AcquireAttempts priorError initial false [p]

namespace AcquireAttempts
variable {initial xs : List (Option Nat)} {t priorError : Bool}

theorem project (history : AcquireAttempts priorError initial t xs) : Reopens initial xs := by
  induction history with
  | begin => exact .begin
  | failed _ ih => exact .interrupted ih
  | retry _ ih => exact .interrupted ih
  | durable _ seen ih => exact .flushed ih seen

theorem noRetryFlush (history : AcquireAttempts true initial t xs) :
    t = true ∧ xs = initial := by
  induction history with
  | begin => exact ⟨rfl,rfl⟩
  | failed _ ih => exact ⟨rfl,ih.2⟩
  | retry _ ih => exact ih
  | durable _ _ ih => cases ih.1

theorem resumeAfterError {flag ys} (prior : AcquireAttempts priorError initial t xs)
    (later : AcquireAttempts true xs flag ys) :
    flag = true ∧ ys = xs ∧ Reopens initial ys := by
  obtain ⟨eq,same⟩ := later.noRetryFlush
  exact ⟨eq,same,same.symm ▸ prior.project⟩

end AcquireAttempts
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
