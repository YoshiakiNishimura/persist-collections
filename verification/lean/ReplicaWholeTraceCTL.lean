import ReplicaCheckedTrace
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

abbrev Revision := Version PersistCollections.State

structure RoundEvidence {s : WholeState} (a : WholeRound s)
    (decode : Data → Option Replication.Bundle) where
  checked : a.Checked
  c : Control
  q : Forecast
  w : MigrationCTL.Window
  last : Revision
  history : History c q (w,bootPhase a.outcome,running) last
  attrs : Side → Payload
  src : decode (raw s.body.val) = some (bundle w s.number attrs .source)
  dst : decode (raw a.body.val) = some (bundle w s.number attrs .target)

namespace RoundEvidence
variable {s : WholeState} {a : WholeRound s} {decode : Data → Option Replication.Bundle}
    (ev : RoundEvidence a decode)
def side := if a.advanced then Side.target else Side.source
def revision := MigrationCTL.version ev.w (side (a := a))

theorem safety (valid : s.Valid) :
    SafeOpen a.finish.entries a.finish.disk a.finish.base a.finish.current.2.1
      a.finish.digest ev.w (bootPhase a.outcome) (side (a := a)) ev.last ev.attrs decode := by
  obtain ⟨good,⟨saved,parents⟩,pub,safe⟩ := wholeStepCTL valid a.initial a.tails a.order
    a.planned a.enc a.run freshLife a.newId ev.history ev.attrs decode ev.src ev.dst
  have mem : a.parent ∈ parents := by rw [(jointProjection pub).2.1]; exact a.recoveredName
  have both := safe a.parent mem a.removed
  cases seen : a.advanced with
  | true =>
    rw [WholeRound.finish,ite_eq_left seen,side,ite_eq_left seen]
    exact (both.1 seen).2.2
  | false =>
    rw [WholeRound.finish,ite_eq_right (by simp [seen]),side,ite_eq_right (by simp [seen])]
    exact (both.2 seen).2.2

theorem monotone : Above ev.revision (MigrationCTL.version ev.w .source) := by
  unfold revision side
  split
  · exact MigrationCTL.ordered _
  · exact RepeatedRecoveryCTL.same _

end RoundEvidence

-- The previous recovered version is the next source. It need not have
-- been acknowledged when the parent sync was uncertain.
def RoundEvidence.report {s : WholeState} {a : WholeRound s} {decode}
    (ev : RoundEvidence a decode) : Prop :=
  let t := a.finish
  let v := ev.revision
  ∀ junk fault, decodeWhole (baseline t.entries [])
      (bootRows t.disk t.base t.current.2.1 junk fault) t.digest decode v.number =
        ok (some (ev.attrs (RoundEvidence.side (a := a)),v)) ∧
    v.value.Valid ∧ Above v ev.last ∧
    AG engine (ev.w,bootPhase a.outcome,recovered (RoundEvidence.side (a := a)))
      (guarantee engine ev.last)

inductive WholeHistory (decode : Data → Option Replication.Bundle)
    (start : WholeState) (initial : Revision) :
    List Bool → WholeState → Revision → List Prop → Prop where
  | nil : WholeHistory decode start initial [] start initial []
  | step {xs s prev reports} (prior : WholeHistory decode start initial xs s prev reports)
      (a : WholeRound s) (ev : RoundEvidence a decode)
      (resume : MigrationCTL.version ev.w .source = prev) :
      WholeHistory decode start initial (a.advanced::xs) a.finish ev.revision (ev.report::reports)
  | exhausted {xs s prev reports} (prior : WholeHistory decode start initial xs s prev reports)
      (blocked : cachedNext s.current false = none) :
      WholeHistory decode start initial (false::xs) s prev reports

theorem historySafety {decode start initial xs s v reports}
    (valid : WholeState.Valid start) (fits : start.Fits)
    (trace : WholeHistory decode start initial xs s v reports) :
    CheckedTrace start xs s ∧ Above v initial ∧ (∀ p ∈ reports, p) := by
  induction trace with
  | nil => exact ⟨.nil,RepeatedRecoveryCTL.same _,by simp⟩
  | exhausted _ blocked ih => exact ⟨.exhausted ih.1 blocked,ih.2⟩
  | step _ a ev resume ih =>
    obtain ⟨plain,bound⟩ := checkedInvariant valid fits ih.1
    have prev := (traceInvariant valid plain).1
    have next := a.fits ev.checked prev bound
    have advance := ev.monotone
    rw [resume] at advance
    refine ⟨.step ih.1 a ev.checked,RepeatedRecoveryCTL.chain advance ih.2.1,?_⟩
    intro p mem
    rcases List.mem_cons.mp mem with rfl | earlier
    · intro junk fault
      exact ev.safety prev [] _ (.refl _) (readSample a.finish next junk fault)
    · exact ih.2.2 p earlier

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
