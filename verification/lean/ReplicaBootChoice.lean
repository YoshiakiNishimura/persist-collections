import ReplicaRetryOutcome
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

def BootAbsent (es : List RawEntry) : Prop :=
  (∃ tails, es.Perm (baseline [] tails)) ∧ createPermitted es = ok true ∧
  replica.try_newest decimalProducer ⟨es,none,∅⟩ = ok (.Ok none)

def BootPresent (es : List RawEntry) (x : Gen) : Prop :=
  createPermitted es = ok false ∧
  replica.try_newest decimalProducer ⟨es,none,∅⟩ = ok (.Ok (some x))

theorem exclusiveBoot {es x} (present : BootPresent es x) (absent : BootAbsent es) : False := by
  have eq := present.1.symm.trans absent.2.1
  simp at eq

theorem firstCreationResolve {pre body a attempt base start five disk f other r}
    (kind : UnitKind) (named : raw pre.val = ReplicaName.name (firstGen five kind))
    (enc : replica.seal_trailer pairAdapter f pre body = ok a)
    (run : replica.publish (diskPublisher pre body (Array.to_slice a) attempt base other) start five = ok (r,disk))
    (accepted : r ≠ .Rejected)
    {new} (binding : Option Nat → Option Nat) (tails : List String) {es : List RawEntry}
    (order : es.Perm (baseline ((firstNamespace (firstGen five kind) disk (decide (binding none = some new)) (acceptedPhase r)).map Prod.fst) tails))
    (fs : Inodes) (fault : Nat → ReplicaSize.Row)
    {t o p} (before : visibleObjects t o = disk) {cuts} (trace : RetryTrace cuts t start) (writes : CutWrites cuts o p)
    (ops : List LaterEdit) (away : ∀ op ∈ ops, awayFromStage base (width five).val op)
    (crash : ∀ k, binding k ∈ jointHistory (acceptedHistory t new r) ops k)
    (stable : prefixVisible (decide (binding none = some new)) (acceptedPhase r) = true → ∀ i, i < (width five).val → base+i ∉ fs.bad →
      (fs.stored (base+i)).map (fun v => v.val) = reopenObjects (fun k => binding (some k)) p (base+i))
    (budget : prefixVisible (decide (binding none = some new)) (acceptedPhase r) = true → 2 * localFaults fs base five < (width five).val) :
    (r = .Uncertain ∧ binding none = none ∧ BootAbsent es) ∨
    (binding none = some new ∧ BootPresent es (firstGen five kind) ∧
      EnvelopeRead five (manifestRows fs base five fault) f pre body) := by
  obtain ⟨permit,scan,vote⟩ := retryTraceVote kind named enc run accepted binding tails order
    fs fault before trace writes ops away crash stable budget
  have parent : binding none ∈ parentChoices new r := crash none
  cases r with
  | Rejected => contradiction
  | Published =>
    simp [parentChoices] at parent
    simp [acceptedPhase,prefixVisible] at permit scan vote
    exact .inr ⟨parent,⟨permit,scan⟩,vote⟩
  | Uncertain =>
    simp [parentChoices] at parent
    rcases parent with kept | lost
    · simp [kept,acceptedPhase,prefixVisible] at permit scan vote
      exact .inr ⟨kept,⟨permit,scan⟩,vote⟩
    · simp [lost,acceptedPhase,prefixVisible,firstNamespace] at permit scan order
      exact .inl ⟨rfl,lost,⟨tails,order⟩,permit,scan⟩

theorem rejectedBoot {pre body trailer attempt base other start five final}
    (run : replica.publish (diskPublisher pre body trailer attempt base other) start five =
      ok (.Rejected,final)) (t : Lifetimes) (new : Nat) (kind : UnitKind) :
    ∃ saved, ∀ (ops : List LaterEdit) (binding : Option Nat → Option Nat),
      (∀ k, binding k ∈ jointHistory (saved,[none]) ops k) →
      ∀ (tails : List String) (es : List RawEntry),
        es.Perm (firstListing five kind (decide (binding none = some new)) tails) →
        BootAbsent es := by
  obtain ⟨_,_,saved,_,retry⟩ := rejectedDiskRetry run t new kind
  refine ⟨saved,?_⟩
  intro ops binding crash tails es order
  obtain ⟨lost,permit,scan⟩ := retry ops binding crash tails es order
  simp [lost,firstListing] at order
  exact ⟨⟨tails,order⟩,permit,scan⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
