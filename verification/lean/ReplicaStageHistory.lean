import ReplicaBindingCrash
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

-- Track the last successfully flushed stage snapshot, not a predicted outcome.
def stageRecorder (other : replica.Barrier → Bool) (good : Nat → Bool)
    (t : Lifetimes) : replica.Publication (Option EntryHistory) where
  run saved op :=
    let pass := match op with
      | .Slot i => good i.val
      | _ => other op
    let next := match op with
      | .SyncStage => if pass then some (stageBarrier t) else saved
      | _ => saved
    ok (pass,next)

theorem visibleBarrier {other good t five r saved pending}
    (pub : replica.publish (stageRecorder other good t) none five = ok (r,saved))
    (seen : firstVisible pending r = true) :
    saved = some (stageBarrier t) ∧ other .SyncStage = true ∧ other .Rename = true := by
  cases five <;> simp [replica.publish,stageRecorder] at pub
  all_goals split_ifs at pub <;> simp at pub <;> obtain ⟨rfl,rfl⟩ := pub <;> simp_all [firstVisible]

inductive LaterEdit where
  | replace (k : Nat) (entry : Option Nat)
  | sync

def applyLater (h : EntryHistory) : LaterEdit → EntryHistory
  | .replace k v => Function.update h k (v :: h k)
  | .sync => fun k => (h k).take 1

def awayFromStage (base n : Nat) : LaterEdit → Prop
  | .replace k _ => k < base ∨ base+n ≤ k
  | .sync => True

theorem laterTrace {base n t h} (prior : DirTrace base n t h) (ops : List LaterEdit)
    (away : ∀ op ∈ ops, awayFromStage base n op) :
    DirTrace base n t (ops.foldl applyLater h) := by
  induction ops generalizing h with
  | nil => exact prior
  | cons op rest ih =>
    apply ih _ (fun x hx => away x (by simp [hx]))
    have safe := away op (by simp)
    cases op with
    | replace k v => exact .edit prior k safe v
    | sync => exact .flush prior

def parentChoices (new : Nat) : replica.Outcome → List (Option Nat)
  | .Rejected => [none]
  | .Uncertain => [some new,none]
  | .Published => [some new]

def phaseMatches : replica.Outcome → FirstPhase → Prop
  | .Rejected, p => p = .writing ∨ p = .staged
  | .Uncertain, p => p = .renamed
  | .Published, p => p = .synced

theorem parentAgreement {r phase new selected}
    (matchPhase : phaseMatches r phase) (choice : selected ∈ parentChoices new r) :
    let pending := decide (selected = some new)
    prefixVisible pending phase = firstVisible pending r ∧
    firstVisible pending r = pending := by
  cases r <;> cases phase <;> simp [phaseMatches,parentChoices,prefixVisible,firstVisible] at *
  all_goals simp_all
theorem stageHistoryVote {pre body a attempt base start five phase disk f}
    (kind : UnitKind) (named : raw pre.val = ReplicaName.name (firstGen five kind))
    (enc : replica.seal_trailer pairAdapter f pre body = ok a)
    (run : FirstPrefix pre body (Array.to_slice a) attempt base start five phase disk)
    {new selected r} (matchPhase : phaseMatches r phase) (choice : selected ∈ parentChoices new r) (tails : List String) {es : List RawEntry}
    (order : es.Perm (baseline ((firstNamespace (firstGen five kind) disk (decide (selected = some new)) phase).map Prod.fst) tails))
    (fs : Inodes) (fault : Nat → ReplicaSize.Row)
    {t o p} (before : visibleObjects t o = disk) (late : Completions t start o p)
    {other good saved binding} (pub : replica.publish (stageRecorder other good t) none five = ok (r,saved))
    (ops : List LaterEdit) (away : ∀ op ∈ ops, awayFromStage base (width five).val op)
    (crash : ∀ k, binding k ∈ (ops.foldl applyLater (saved.getD (fun _ => [none]))) k)
    (stable : prefixVisible (decide (selected = some new)) phase = true → ∀ i, i < (width five).val → base+i ∉ fs.bad →
      (fs.stored (base+i)).map (fun v => v.val) = reopenObjects binding p (base+i))
    (budget : prefixVisible (decide (selected = some new)) phase = true → 2 * localFaults fs base five < (width five).val) :
    let seen := prefixVisible (decide (selected = some new)) phase
    createPermitted es = ok (!seen) ∧
    replica.try_newest decimalProducer ⟨es,none,∅⟩ =
      ok (.Ok (if seen then some (firstGen five kind) else none)) ∧
    (seen = true → EnvelopeRead five (manifestRows fs base five fault) f pre body) := by
  have agree := parentAgreement matchPhase choice
  refine bindingPrefixVote kind named enc run _ tails order fs fault before late ?_ crash stable budget
  intro visible
  rw [agree.1] at visible
  have sync := (visibleBarrier pub visible).1
  rw [sync]
  exact laterTrace .synced ops away

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
