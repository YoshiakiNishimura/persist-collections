import ReplicaParentHistory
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

def acceptedPhase : replica.Outcome → FirstPhase
  | .Uncertain => .renamed
  | .Published => .synced
  | .Rejected => .writing

def acceptedHistory (t : Lifetimes) (new : Nat) (r : replica.Outcome) : RecordedDir :=
  (some (stageBarrier t),parentChoices new r)

set_option maxHeartbeats 1000000 in
theorem replayAccepted {other good five r}
    (pub : replica.publish (barriers other good) () five = ok (r,()))
    (accepted : r ≠ .Rejected) (t : Lifetimes) (new : Nat) :
    replica.publish (jointRecorder other good t new) (none,[none]) five =
      ok (r,acceptedHistory t new r) := by
  cases five <;> simp [replica.publish,barriers,jointRecorder] at pub ⊢
  all_goals split_ifs at pub <;> simp at pub <;> subst r <;>
    simp_all [acceptedHistory,parentChoices]

theorem acceptedPrefix {pre body trailer attempt base other start five r disk}
    (run : replica.publish (diskPublisher pre body trailer attempt base other) start five =
      ok (r,disk)) (accepted : r ≠ .Rejected) :
    FirstPrefix pre body trailer attempt base start five (acceptedPhase r) disk ∧
    phaseMatches r (acceptedPhase r) := by
  have seq := (publishSequence run accepted).1
  cases r with
  | Rejected => contradiction
  | Uncertain => exact ⟨.rename (.staged seq),rfl⟩
  | Published => exact ⟨.sync (.rename (.staged seq)),rfl⟩
theorem diskHistoryVote {pre body a attempt base start five disk f other r}
    (kind : UnitKind) (named : raw pre.val = ReplicaName.name (firstGen five kind))
    (enc : replica.seal_trailer pairAdapter f pre body = ok a)
    (run : replica.publish (diskPublisher pre body (Array.to_slice a) attempt base other) start five = ok (r,disk))
    (accepted : r ≠ .Rejected)
    {new} (binding : Option Nat → Option Nat) (tails : List String) {es : List RawEntry}
    (order : es.Perm (baseline ((firstNamespace (firstGen five kind) disk (decide (binding none = some new)) (acceptedPhase r)).map Prod.fst) tails))
    (fs : Inodes) (fault : Nat → ReplicaSize.Row)
    {t o p} (before : visibleObjects t o = disk) (late : Completions t start o p)
    (ops : List LaterEdit) (away : ∀ op ∈ ops, awayFromStage base (width five).val op)
    (crash : ∀ k, binding k ∈ jointHistory (acceptedHistory t new r) ops k)
    (stable : prefixVisible (decide (binding none = some new)) (acceptedPhase r) = true → ∀ i, i < (width five).val → base+i ∉ fs.bad →
      (fs.stored (base+i)).map (fun v => v.val) = reopenObjects (fun k => binding (some k)) p (base+i))
    (budget : prefixVisible (decide (binding none = some new)) (acceptedPhase r) = true → 2 * localFaults fs base five < (width five).val) :
    let seen := prefixVisible (decide (binding none = some new)) (acceptedPhase r)
    createPermitted es = ok (!seen) ∧
    replica.try_newest decimalProducer ⟨es,none,∅⟩ =
      ok (.Ok (if seen then some (firstGen five kind) else none)) ∧
    (seen = true → EnvelopeRead five (manifestRows fs base five fault) f pre body) := by
  obtain ⟨prefixRun,matchPhase⟩ := acceptedPrefix run accepted
  have pub := replayAccepted (publishSequence run accepted).2 accepted t new
  exact jointHistoryVote kind named enc prefixRun binding matchPhase tails order fs fault
    before late pub ops away crash stable budget

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
