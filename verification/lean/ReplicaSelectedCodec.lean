import ReplicaCodecCarry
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

variable {decode : Data → Option Replication.Bundle} {s : WholeState}
  {w u : MigrationCTL.Window} {m n : Payload} {c q last}

def selectedAttrs (m n : Payload) : Side → Payload
  | .source => m
  | .target => n

theorem selectedCodec (src : SourceCodec decode s w m) (a : WholeRound s)
    (dst : a.advanced = true → TargetCodec decode a w n) :
    decode (raw a.finish.body.val) =
      some (bundle w s.number (selectedAttrs m n) (chosen (bootPhase a.outcome) a.advanced)) := by
  rw [a.sideEq]
  cases seen : a.advanced
  · simpa [SourceCodec,WholeRound.finish,seen,bundle,selectedAttrs,MigrationCTL.store,
      RoundEvidence.side] using src
  · simpa [TargetCodec,WholeRound.finish,seen,bundle,selectedAttrs,MigrationCTL.store,
      RoundEvidence.side] using dst seen

theorem selectedSafety (valid : s.Valid) (prior : History c q (w,pinned,running) last)
    (src : SourceCodec decode s w m) (a : WholeRound s)
    (dst : a.advanced = true → TargetCodec decode a w n) :
    let t := a.finish
    SafeOpen t.entries t.disk t.base t.current.2.1 t.digest w (bootPhase a.outcome)
      (chosen (bootPhase a.outcome) a.advanced) (publicationAck w last a.outcome)
      (selectedAttrs m n) decode := by
  intro t tails es order later
  obtain ⟨head,num⟩ := a.preserve valid
  refine selectedWholeCTLAt s.number (publicationPath prior a.outcome) a.advanced
    (WholeHead.opened head later tails order) _ _ (selectedCodec src a dst) ?_
  rw [WholeHead.number head,num,a.sideEq]
  cases seen : a.advanced <;> simp [RoundEvidence.side,bundle,seen]

theorem retainedSource (valid : s.Valid) (prior : History c q (w,pinned,running) last)
    (src : SourceCodec decode s w m) (a : WholeRound s) (old : a.advanced = false) :
    let t := a.finish
    SafeOpen t.entries t.disk t.base t.current.2.1 t.digest w (bootPhase a.outcome)
      .source (publicationAck w last a.outcome) (fun _ => m) decode := by
  have safe := selectedSafety (n := m) valid prior src a (by simp [old])
  have eq : selectedAttrs m m = fun _ => m := by funext side; cases side <;> rfl
  rw [a.sideEq,eq,RoundEvidence.side,old] at safe
  exact safe

theorem selectedCarry (valid : s.Valid) (src : SourceCodec decode s w m)
    (a : WholeRound s) (dst : a.advanced = true → TargetCodec decode a w n)
    (pin : MigrationCTL.pins w (chosen (bootPhase a.outcome) a.advanced) u) :
    SourceCodec decode a.finish u (if a.advanced then n else m) := by
  unfold SourceCodec
  rw [selectedCodec src a dst,(a.preserve valid).2,pin.1,a.sideEq]
  cases seen : a.advanced <;> simp [RoundEvidence.side,bundle,seen,selectedAttrs]

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
