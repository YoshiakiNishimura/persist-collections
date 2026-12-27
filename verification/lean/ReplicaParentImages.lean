import ReplicaEncodedTrace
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

namespace WholeRound
variable {s : WholeState} (a : WholeRound s)

def image (uncertain : a.outcome = .Uncertain) (keep : Bool) : WholeRound s :=
  { a with
    parent := if keep then some a.newId else none
    recoveredName := by cases keep <;> simp [uncertain,parentChoices] }

@[simp] theorem imageAdvanced (uncertain : a.outcome = .Uncertain) (keep : Bool) :
    (a.image uncertain keep).advanced = keep := by
  cases keep <;> simp [image,advanced]

theorem bothIffUncertain :
    (none ∈ parentChoices a.newId a.outcome ∧
      some a.newId ∈ parentChoices a.newId a.outcome) ↔ a.outcome = .Uncertain := by
  cases a.outcome <;> simp [parentChoices]

end WholeRound

theorem bothParentImages {k start first xs s w c q last m n}
    (h : EncodedTrace k start first xs s w c q last m)
    (valid : start.Valid) (fits : start.Fits)
    (a : WholeRound s) (check : a.Checked) (uncertain : a.outcome = .Uncertain)
    (encoded : k.encode ⟨s.number+1,n,w.dst.media⟩ = some a.body) (keep : Bool) :
    let b := a.image uncertain keep
    let t := b.finish
    b.disk = a.disk ∧ b.advanced = keep ∧
    t.number = start.number + (keep::xs).count true ∧ t.Fits ∧
    Above (MigrationCTL.version w (if keep then .target else .source))
      (MigrationCTL.version first .source) ∧
    SafeOpen t.entries t.disk t.base t.current.2.1 t.digest w (bootPhase .Uncertain)
      (if keep then .target else .source) last (selectedAttrs m n) k.decode := by
  have read := h.read valid fits (a.image uncertain keep) check (n := n) (fun _ => encoded)
  dsimp only at read
  rw [(a.image uncertain keep).sideEq,RoundEvidence.side,a.imageAdvanced,
    show (a.image uncertain keep).outcome = .Uncertain from uncertain] at read
  exact ⟨rfl,a.imageAdvanced uncertain keep,read⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
