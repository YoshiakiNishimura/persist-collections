import ReplicaLinkedHistory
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

def SourceCodec (decode : Data → Option Replication.Bundle) (s : WholeState)
    (w : MigrationCTL.Window) (m : Payload) :=
  decode (raw s.body.val) = some ⟨s.number,m,w.src.media⟩

def TargetCodec (decode : Data → Option Replication.Bundle) {s : WholeState}
    (a : WholeRound s) (w : MigrationCTL.Window) (m : Payload) :=
  decode (raw a.body.val) = some ⟨s.number+1,m,w.dst.media⟩

variable {decode : Data → Option Replication.Bundle} {s : WholeState}
  {w u : MigrationCTL.Window} {m n : Payload}

def codecLink (src : SourceCodec decode s w m) (a : WholeRound s) (check : a.Checked)
    (dst : TargetCodec decode a w n) : LinkedRound a decode w :=
  ⟨check,(fun | .source => m | .target => n),by simpa [SourceCodec,bundle,MigrationCTL.store] using src,
    by simpa [TargetCodec,bundle,MigrationCTL.store] using dst⟩

theorem carryCodec (valid : s.Valid) (src : SourceCodec decode s w m)
    (a : WholeRound s) (dst : TargetCodec decode a w n)
    (pin : MigrationCTL.pins w (chosen (bootPhase a.outcome) a.advanced) u) :
    SourceCodec decode a.finish u (if a.advanced then n else m) := by
  rw [a.sideEq] at pin
  unfold SourceCodec
  rw [(a.preserve valid).2,pin.1]
  cases seen : a.advanced
  · simpa [SourceCodec,TargetCodec,WholeRound.finish,RoundEvidence.side,seen,MigrationCTL.store] using
      (show SourceCodec decode s w m from src)
  · simpa [SourceCodec,TargetCodec,WholeRound.finish,RoundEvidence.side,seen,MigrationCTL.store] using
      (show TargetCodec decode a w n from dst)

structure Carried (decode : Data → Option Replication.Bundle) (start : WholeState)
    (initial : MigrationCTL.Window) (xs : List Bool) (s : WholeState) (w : MigrationCTL.Window)
    (c : Control) (q : Forecast) (last : Revision) (m : Payload) : Prop where
  trace : LinkedHistory decode start initial xs s w c q last
  valid : s.Valid
  source : SourceCodec decode s w m

variable {start initial xs c q last}

theorem Carried.begin (valid : s.Valid) (src : SourceCodec decode s w m) (c q) :
    Carried decode s w [] s w c q (MigrationCTL.version w .source) m :=
  ⟨.begin c q,valid,src⟩

theorem Carried.step (h : Carried decode start initial xs s w c q last m)
    (a : WholeRound s) (check : a.Checked) (dst : TargetCodec decode a w n)
    (pin : MigrationCTL.pins w (chosen (bootPhase a.outcome) a.advanced) u)
    (fresh : Forecast) :
    Carried decode start initial (a.advanced::xs) a.finish u
      (AdaptiveReplication.resume c q (recovered (chosen (bootPhase a.outcome) a.advanced)))
      fresh (publicationAck w last a.outcome) (if a.advanced then n else m) :=
  ⟨.step h.trace a (codecLink h.source a check dst) u pin fresh,
    (a.preserve h.valid).1,carryCodec h.valid h.source a dst pin⟩

theorem Carried.terminal (h : Carried decode start initial xs s w c q last m)
    (valid : start.Valid) (fits : start.Fits)
    (a : WholeRound s) (check : a.Checked) (dst : TargetCodec decode a w n) :
    let ev := (codecLink h.source a check dst).evidence (linkedProjection h.trace).1
    Above ev.revision (MigrationCTL.version initial .source) ∧ ev.report :=
  (linkedTerminal valid fits h.trace a (codecLink h.source a check dst)).2

theorem Carried.exactGeneration (h : Carried decode start initial xs s w c q last m)
    (valid : start.Valid) (fits : start.Fits) :
    decode (raw s.body.val) = some ⟨start.number + xs.count true,m,w.src.media⟩ := by
  obtain ⟨_,reports,history⟩ := linkedProjection h.trace
  have plain := (checkedInvariant valid fits (historySafety valid fits history).1).1
  rw [← (traceInvariant valid plain).2.1]
  exact h.source

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
