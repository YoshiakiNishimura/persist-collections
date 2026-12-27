import ReplicaSelectedTrace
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

-- Encoding can fail, for instance when a payload exceeds the buffer limit.
structure BodyCodec where
  encode : Replication.Bundle → Option Buffer
  decode : Data → Option Replication.Bundle
  roundTrip : ∀ b buf, encode b = some buf → decode (raw buf.val) = some b

def Written (k : BodyCodec) {s : WholeState} (a : WholeRound s)
    (w : MigrationCTL.Window) (n : Payload) :=
  a.advanced = true → k.encode ⟨s.number+1,n,w.dst.media⟩ = some a.body

inductive EncodedTrace (k : BodyCodec) (start : WholeState) (first : MigrationCTL.Window) :
    List Bool → WholeState → MigrationCTL.Window → Control → Forecast → Revision → Payload → Prop where
  | begin (c q m) (encoded : k.encode ⟨start.number,m,first.src.media⟩ = some start.body) :
      EncodedTrace k start first [] start first c q (MigrationCTL.version first .source) m
  | step {xs s w c q last m} (prior : EncodedTrace k start first xs s w c q last m)
      (a : WholeRound s) (check : a.Checked) (n : Payload) (written : Written k a w n)
      (u : MigrationCTL.Window) (pin : MigrationCTL.pins w (chosen (bootPhase a.outcome) a.advanced) u)
      (fresh : Forecast) :
      EncodedTrace k start first (a.advanced::xs) a.finish u
        (AdaptiveReplication.resume c q (recovered (chosen (bootPhase a.outcome) a.advanced)))
        fresh (publicationAck w last a.outcome) (if a.advanced then n else m)
  | exhausted {xs s w c q last m} (prior : EncodedTrace k start first xs s w c q last m)
      (blocked : cachedNext s.current false = none) :
      EncodedTrace k start first (false::xs) s w c q last m

variable {k start first xs s w c q last m n}
theorem EncodedTrace.fold (h : EncodedTrace k start first xs s w c q last m)
    (valid : start.Valid) (fits : start.Fits) :
    SelectedTrace k.decode start (MigrationCTL.version first .source) xs s w c q last m := by
  induction h with
  | begin c q m enc => exact .begin (k.roundTrip _ _ enc) c q
  | exhausted _ blocked ih => exact ih.exhausted blocked
  | step _ a check n written u pin fresh ih =>
    exact ih.step valid fits a check (fun yes => k.roundTrip _ _ (written yes)) pin fresh

theorem EncodedTrace.read (h : EncodedTrace k start first xs s w c q last m)
    (valid : start.Valid) (fits : start.Fits)
    (a : WholeRound s) (check : a.Checked) (written : Written k a w n) :
    let t := a.finish
    t.number = start.number + (a.advanced::xs).count true ∧ t.Fits ∧
    Above (MigrationCTL.version w (chosen (bootPhase a.outcome) a.advanced))
      (MigrationCTL.version first .source) ∧
    SafeOpen t.entries t.disk t.base t.current.2.1 t.digest w (bootPhase a.outcome)
      (chosen (bootPhase a.outcome) a.advanced) (publicationAck w last a.outcome)
      (selectedAttrs m n) k.decode :=
  (h.fold valid fits).terminal valid fits a check (fun yes => k.roundTrip _ _ (written yes))

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
