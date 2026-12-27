import ReplicaSelectedCodec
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

structure SelectedTrace (decode : Data → Option Replication.Bundle) (start : WholeState)
    (initial : Revision) (xs : List Bool) (s : WholeState) (w : MigrationCTL.Window)
    (c : Control) (q : Forecast) (last : Revision) (m : Payload) : Prop where
  checked : CheckedTrace start xs s
  path : History c q (w,pinned,running) last
  source : SourceCodec decode s w m
  floor : Above (MigrationCTL.version w .source) initial

namespace SelectedTrace
variable {decode : Data → Option Replication.Bundle} {s start : WholeState}
  {w u : MigrationCTL.Window} {m n : Payload} {c q last initial xs}

theorem begin (src : SourceCodec decode s w m) (c q) :
    SelectedTrace decode s (MigrationCTL.version w .source) [] s w c q
      (MigrationCTL.version w .source) m :=
  ⟨.nil,.begin c q w,src,RepeatedRecoveryCTL.same _⟩

theorem step (h : SelectedTrace decode start initial xs s w c q last m)
    (valid : start.Valid) (fits : start.Fits) (a : WholeRound s) (check : a.Checked)
    (dst : a.advanced = true → TargetCodec decode a w n)
    (pin : MigrationCTL.pins w (chosen (bootPhase a.outcome) a.advanced) u)
    (fresh : Forecast) :
    SelectedTrace decode start initial (a.advanced::xs) a.finish u
      (AdaptiveReplication.resume c q (recovered (chosen (bootPhase a.outcome) a.advanced)))
      fresh (publicationAck w last a.outcome) (if a.advanced then n else m) := by
  have prev := (traceInvariant valid (checkedInvariant valid fits h.checked).1).1
  obtain ⟨path,eq⟩ := publicationResume h.path a.outcome a.advanced u pin fresh
  refine ⟨.step h.checked a check,path,selectedCarry prev h.source a dst pin,?_⟩
  rw [eq,a.sideEq,RoundEvidence.side]
  split
  · exact RepeatedRecoveryCTL.chain (MigrationCTL.ordered w) h.floor
  · exact h.floor

theorem exhausted (h : SelectedTrace decode start initial xs s w c q last m)
    (blocked : cachedNext s.current false = none) :
    SelectedTrace decode start initial (false::xs) s w c q last m :=
  ⟨.exhausted h.checked blocked,h.path,h.source,h.floor⟩

theorem terminal (h : SelectedTrace decode start initial xs s w c q last m)
    (valid : start.Valid) (fits : start.Fits) (a : WholeRound s) (check : a.Checked)
    (dst : a.advanced = true → TargetCodec decode a w n) :
    let t := a.finish
    t.number = start.number + (a.advanced::xs).count true ∧ t.Fits ∧
    Above (MigrationCTL.version w (chosen (bootPhase a.outcome) a.advanced)) initial ∧
    SafeOpen t.entries t.disk t.base t.current.2.1 t.digest w (bootPhase a.outcome)
      (chosen (bootPhase a.outcome) a.advanced) (publicationAck w last a.outcome)
      (selectedAttrs m n) decode := by
  have prev := (traceInvariant valid (checkedInvariant valid fits h.checked).1).1
  obtain ⟨plain,bound⟩ := checkedInvariant valid fits (.step h.checked a check)
  refine ⟨(traceInvariant valid plain).2.1,bound,?_,selectedSafety prev h.path h.source a dst⟩
  rw [a.sideEq,RoundEvidence.side]
  split
  · exact RepeatedRecoveryCTL.chain (MigrationCTL.ordered w) h.floor
  · exact h.floor

end SelectedTrace
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
