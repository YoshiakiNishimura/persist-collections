import ReplicaStageHistory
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

abbrev RecordedDir := Option EntryHistory × List (Option Nat)

def jointRecorder (other : replica.Barrier → Bool) (good : Nat → Bool)
    (t : Lifetimes) (new : Nat) : replica.Publication RecordedDir where
  run s op :=
    let pass := match op with
      | .Slot i => good i.val
      | _ => other op
    let next := match op with
      | .SyncStage => (some (stageBarrier t),s.2)
      | .Rename => (s.1,some new :: s.2)
      | .SyncParent => (s.1,s.2.take 1)
      | _ => s
    ok (pass,if pass then next else s)

set_option maxHeartbeats 1500000 in
theorem jointProjection {other good t new five r saved parents}
    (pub : replica.publish (jointRecorder other good t new) (none,[none]) five =
      ok (r,saved,parents)) :
    replica.publish (stageRecorder other good t) none five = ok (r,saved) ∧
    parents = parentChoices new r ∧
    replica.publish (publicationFlags other good) (false,false) five = ok (r,flagsAfter r) := by
  cases five <;> simp [replica.publish,jointRecorder,stageRecorder,publicationFlags] at pub ⊢
  all_goals split_ifs at pub <;> simp at pub <;> obtain ⟨rfl,rfl,rfl⟩ := pub <;> simp_all [parentChoices,flagsAfter]

def jointHistory (s : RecordedDir) (ops : List LaterEdit) : Option Nat → List (Option Nat)
  | none => s.2
  | some k => ops.foldl applyLater (s.1.getD (fun _ => [none])) k
theorem jointHistoryVote {pre body a attempt base start five phase disk f}
    (kind : UnitKind) (named : raw pre.val = ReplicaName.name (firstGen five kind))
    (enc : replica.seal_trailer pairAdapter f pre body = ok a)
    (run : FirstPrefix pre body (Array.to_slice a) attempt base start five phase disk)
    {new r} (binding : Option Nat → Option Nat) (matchPhase : phaseMatches r phase) (tails : List String) {es : List RawEntry}
    (order : es.Perm (baseline ((firstNamespace (firstGen five kind) disk (decide (binding none = some new)) phase).map Prod.fst) tails))
    (fs : Inodes) (fault : Nat → ReplicaSize.Row)
    {t o p} (before : visibleObjects t o = disk) (late : Completions t start o p)
    {other good s} (pub : replica.publish (jointRecorder other good t new) (none,[none]) five = ok (r,s))
    (ops : List LaterEdit) (away : ∀ op ∈ ops, awayFromStage base (width five).val op)
    (crash : ∀ k, binding k ∈ jointHistory s ops k)
    (stable : prefixVisible (decide (binding none = some new)) phase = true → ∀ i, i < (width five).val → base+i ∉ fs.bad →
      (fs.stored (base+i)).map (fun v => v.val) = reopenObjects (fun k => binding (some k)) p (base+i))
    (budget : prefixVisible (decide (binding none = some new)) phase = true → 2 * localFaults fs base five < (width five).val) :
    let seen := prefixVisible (decide (binding none = some new)) phase
    createPermitted es = ok (!seen) ∧
    replica.try_newest decimalProducer ⟨es,none,∅⟩ =
      ok (.Ok (if seen then some (firstGen five kind) else none)) ∧
    (seen = true → EnvelopeRead five (manifestRows fs base five fault) f pre body) := by
  obtain ⟨saved,parents⟩ := s
  obtain ⟨stage,names,_⟩ := jointProjection pub
  have choice : binding none ∈ parents := crash none
  rw [names] at choice
  exact stageHistoryVote kind named enc run matchPhase choice tails order fs fault before late
    stage ops away (binding := fun k => binding (some k)) (fun k => crash (some k)) stable budget

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
