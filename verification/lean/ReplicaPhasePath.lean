import ReplicaWholeTraceCTL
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

def publicationAck (w : MigrationCTL.Window) (last : Revision) (r : replica.Outcome) :=
  match r with
  | .Published => if w.update then MigrationCTL.version w .target else last
  | _ => last

theorem phaseAdvance {c q w last p next}
    (prior : History c q (w,p,running) last)
    (step : MigrationCTL.advance w p = some next) (notCommit : next ≠ committed) :
    History c q (w,next,running) last := by
  have mem : ∀ r, r ∈ (MigrationCTL.protocol w).phases := by
    intro r; cases r <;> simp [MigrationCTL.protocol]
  have edge := RecoveryCTL.canAdvance (MigrationCTL.protocol w) p next (mem p) (mem next) step
  simpa [ack,engine,notCommit] using History.localStep prior edge

theorem publicationPath {c q w last}
    (prior : History c q (w,pinned,running) last) (r : replica.Outcome) :
    History c q (w,bootPhase r,running) (publicationAck w last r) := by
  have copyingRun := phaseAdvance (next := copying) prior rfl (by simp)
  have validatedRun := phaseAdvance (next := validated) copyingRun rfl (by simp)
  have syncedRun := phaseAdvance (next := synced) validatedRun rfl (by simp)
  have switchRun := phaseAdvance (next := switching) syncedRun rfl (by simp)
  cases r with
  | Rejected => exact prior
  | Uncertain => exact switchRun
  | Published =>
    cases update : w.update with
    | false =>
      have active := phaseAdvance (next := activated) switchRun
        (by simp [MigrationCTL.advance,update]) (by simp)
      simpa [bootPhase,publicationAck,update] using
        phaseAdvance (next := cleanup) active rfl (by simp)
    | true =>
      have edge := RecoveryCTL.canAdvance (MigrationCTL.protocol w) switching committed
        (by simp [MigrationCTL.protocol]) (by simp [MigrationCTL.protocol])
        (by simp [MigrationCTL.protocol,MigrationCTL.advance,update])
      have commit : History c q (w,committed,running) (MigrationCTL.version w .target) := by
        simpa [ack,engine,lower,MigrationCTL.floor] using History.localStep switchRun edge
      simpa [bootPhase,publicationAck,update] using
        phaseAdvance (next := cleanup) commit rfl (by simp)

theorem publicationResume {c q w last}
    (prior : History c q (w,pinned,running) last) (r : replica.Outcome) (kept : Bool)
    (u : MigrationCTL.Window) (pin : MigrationCTL.pins w (chosen (bootPhase r) kept) u)
    (fresh : Forecast) :
    History (AdaptiveReplication.resume c q (recovered (chosen (bootPhase r) kept))) fresh
      (u,pinned,running) (publicationAck w last r) ∧
    MigrationCTL.version u .source = MigrationCTL.version w (chosen (bootPhase r) kept) := by
  have restartRun := restart (publicationPath prior r) kept
  have legal : engine.resume w (bootPhase r,recovered (chosen (bootPhase r) kept)) u :=
    MigrationCTL.Resume.restart pin
  refine ⟨?_,MigrationCTL.pinnedVersion w pin⟩
  simpa [ack,engine] using History.next restartRun legal fresh

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
