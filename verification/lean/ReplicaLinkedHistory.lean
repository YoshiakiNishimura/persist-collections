import ReplicaPhasePath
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

structure LinkedRound {s : WholeState} (a : WholeRound s)
    (decode : Data → Option Replication.Bundle) (w : MigrationCTL.Window) where
  checked : a.Checked
  attrs : Side → Payload
  src : decode (raw s.body.val) = some (bundle w s.number attrs .source)
  dst : decode (raw a.body.val) = some (bundle w s.number attrs .target)

def LinkedRound.evidence {s} {a : WholeRound s} {decode w c q last}
    (link : LinkedRound a decode w) (prior : History c q (w,pinned,running) last) :
    RoundEvidence a decode :=
  ⟨link.checked,c,q,w,publicationAck w last a.outcome,publicationPath prior a.outcome,
    link.attrs,link.src,link.dst⟩

theorem WholeRound.sideEq {s} (a : WholeRound s) :
    chosen (bootPhase a.outcome) a.advanced = RoundEvidence.side (a := a) := by
  obtain ⟨_,_,_,_,vis⟩ := a.recorded
  have phase : Replication.visible (bootPhase a.outcome) a.advanced = a.advanced := by
    cases r : a.outcome <;> rw [r] at vis <;> exact vis
  rw [chosen,phase]
  rfl

inductive LinkedHistory (decode : Data → Option Replication.Bundle)
    (start : WholeState) (initial : MigrationCTL.Window) :
    List Bool → WholeState → MigrationCTL.Window → Control → Forecast → Revision → Prop where
  | begin (c q) : LinkedHistory decode start initial [] start initial c q
      (MigrationCTL.version initial .source)
  | step {xs s w c q last} (prior : LinkedHistory decode start initial xs s w c q last)
      (a : WholeRound s) (link : LinkedRound a decode w) (u : MigrationCTL.Window)
      (pin : MigrationCTL.pins w (chosen (bootPhase a.outcome) a.advanced) u)
      (fresh : Forecast) :
      LinkedHistory decode start initial (a.advanced::xs) a.finish u
        (AdaptiveReplication.resume c q (recovered (chosen (bootPhase a.outcome) a.advanced)))
        fresh (publicationAck w last a.outcome)
  | exhausted {xs s w c q last} (prior : LinkedHistory decode start initial xs s w c q last)
      (blocked : cachedNext s.current false = none) :
      LinkedHistory decode start initial (false::xs) s w c q last

variable {decode start initial xs s w c q last}
theorem linkedProjection (trace : LinkedHistory decode start initial xs s w c q last) :
    History c q (w,pinned,running) last ∧
    ∃ reports, WholeHistory decode start (MigrationCTL.version initial .source)
      xs s (MigrationCTL.version w .source) reports := by
  induction trace with
  | begin c q => exact ⟨History.begin c q _,[],.nil⟩
  | exhausted _ blocked ih =>
    obtain ⟨path,r,h⟩ := ih
    exact ⟨path,r,.exhausted h blocked⟩
  | step _ a link u pin fresh ih =>
    obtain ⟨path,r,h⟩ := ih
    obtain ⟨next,eq⟩ := publicationResume path a.outcome a.advanced u pin fresh
    rw [a.sideEq] at eq
    rw [eq]
    exact ⟨next,_,.step h a (link.evidence path) rfl⟩

-- Any prefix may end with a read, without requiring another window to be pinned.
theorem linkedTerminal (valid : WholeState.Valid start) (fits : start.Fits)
    (trace : LinkedHistory decode start initial xs s w c q last)
    (a : WholeRound s) (link : LinkedRound a decode w) :
    let ev := link.evidence (linkedProjection trace).1
    CheckedTrace start (a.advanced::xs) a.finish ∧
    Above ev.revision (MigrationCTL.version initial .source) ∧ ev.report := by
  let ev := link.evidence (linkedProjection trace).1
  obtain ⟨reports,h⟩ := (linkedProjection trace).2
  obtain ⟨okTrace,above,all⟩ := historySafety valid fits (.step h a ev rfl)
  exact ⟨okTrace,above,all ev.report (by simp)⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
