import ReplicaPinnedCleanup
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
open MigrationCTL.Phase

-- 'checked' is the state immediately after the second verify_at.
-- Between that lookup and rmdir only the entry binding may change here.
inductive FinishTrace (fd : DirKey) (statOK : Bool) (exit : Option replica.Outcome)
    (s : StageFS) : Option DirKey → StageFS → Prop where
  | stop {t} (prefixRun : linuxFinish fd statOK exit s t) : FinishTrace fd statOK exit s none t
  | removed {checked : StageFS} (requested : requestsRemoval exit
        (matchesStage fd statOK s.named) = true)
      (sweep : PinnedSweep fd s checked) (verified : checked.named = some fd)
      (atCall : DirKey) (vacant : checked.dirs atCall = fun _ => none) :
      FinishTrace fd statOK exit s (some atCall) {checked with named := none}

theorem finishRefines {fd statOK exit s removed t}
    (trace : FinishTrace fd statOK exit s removed t) :
    linuxFinish fd statOK exit s t := by
  cases trace with
  | stop h => exact h
  | removed req sweep _ _ _ =>
    simp only [linuxFinish,req,ite_true]
    exact .rebind sweep none

theorem replacementEmpty {fd statOK exit s k t}
    (trace : FinishTrace fd statOK exit s (some k) t) (other : k ≠ fd) :
    s.dirs k = (fun _ => none) ∧ t.dirs k = s.dirs k ∧ t.bytes = s.bytes ∧
      t.named = none := by
  cases trace with
  | removed _ sweep _ _ vacant =>
    obtain ⟨bytes,frame⟩ := sweepFrame sweep
    exact ⟨(frame k other).symm.trans vacant,frame k other,bytes,rfl⟩

theorem emptyReplacementPossible (fd k : DirKey) (s : StageFS)
    (held : s.named = some fd) (vacant : s.dirs k = fun _ => none) :
    FinishTrace fd true (some .Rejected) s (some k) {s with named := none} := by
  exact .removed (by simp [requestsRemoval,matchesStage,held]) .start held k vacant

theorem finishFrame {fd statOK exit s removed t live initial}
    (stage : AtStage live fd initial s) (trace : FinishTrace fd statOK exit s removed t) :
    (removed ≠ none → exit = some .Rejected ∧ statOK = true ∧ s.named = some fd) ∧
    (∀ id, live id → t.bytes id = initial.bytes id) ∧
    ∀ k, k ≠ fd → t.dirs k = initial.dirs k := by
  refine ⟨?_,(linuxFinishSafety stage (finishRefines trace)).2⟩
  cases trace with
  | stop _ => simp
  | removed req _ _ _ _ =>
    cases statOK <;> rcases exit with _|(_|_|_) <;> cases e : s.named <;>
      simp [requestsRemoval,matchesStage,e,Prod.ext_iff] at req ⊢
    grind

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
