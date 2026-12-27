import ReplicaCallPath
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
namespace HeldRoot

namespace Reopened
variable {diff : Bool}

variable {E : Type}

inductive CrashPath where
  | preflight
  | notRenamed
  | replyLost (survived : Bool)
  | verificationFailed (survived : Bool)
  | syncFailed (survived : Bool)
  | durable

def calls : CrashPath → RenamePath
  | .preflight => .preflightFailed
  | .notRenamed | .replyLost _ => .unacknowledged
  | .verificationFailed _ => .acknowledged .verificationFailed
  | .syncFailed _ => .acknowledged .syncFailed
  | .durable => .acknowledged .synced

def survived : CrashPath → Bool
  | .preflight | .notRenamed => false
  | .replyLost b | .verificationFailed b | .syncFailed b => b
  | .durable => true

def stagedCycle {s : Ledger diff} (c : Cycle s) (p : CrashPath) : Cycle s :=
  { c with request := { c.request with kept := survived p } }

def imageOp {s : Ledger diff} (c : Cycle s) (p : CrashPath) :=
  lowerOp (opOf (pathCycle (stagedCycle c p) (calls p)))

def readsImage (w : World diff) (b : Buffer) : Prop :=
  w.last ≤ w.round.head.val ∧
  ∀ slots, readNamedFull w.round.files slots w.round.vote w.round.head diff w.round.store =
    ok (some (raw b.val))

theorem imageOf (w : World diff) : readsImage w w.round.bytes := by
  have inv := crashInvariant w.history
  exact ⟨inv.2.2.2,fun slots => (historyRead inv.1 slots).1⟩

theorem pathImage {s t : Ledger diff} (c : Cycle s) (p : CrashPath) {e}
    (step : cycleStep s (imageOp c p) e t) :
    ReaderSafe s t ∧
    match cachedNext (roundGen diff s.now.world.round) false with
    | none => e = none ∧ t.now.world = s.now.world ∧ readsImage t.now.world s.now.world.round.bytes
    | some head =>
      ∃ result tag, actualEvent (classify (renameBit (calls p))) e = some (result,tag) ∧
        readsImage t.now.world (if firstVisible (survived p) result then
          c.request.bytes else s.now.world.round.bytes) ∧
        ∀ (T : Type) (cause : replica.Barrier → T), ∃ latch,
          pathRun (pathCycle (stagedCycle c p) (calls p)).cycle.request.toRequest head
            (calls p) cause = ok (result,latch) ∧
          latch.inner.2 = tag ∧ reuse latch = ok (allowed result) := by
  obtain ⟨safe,_⟩ := pathStep (E := Unit) (stagedCycle c p) (calls p) step
  refine ⟨safe,?_⟩
  have hit := (cycleObservation step).1
  have read := imageOf t.now.world
  unfold observed at hit
  cases alloc : cachedNext (roundGen diff s.now.world.round) false <;> rw [alloc] at hit
  · cases e with
    | none =>
      have eq : t.now.world = s.now.world := hit.2
      exact ⟨rfl,eq,by rw [eq]; exact imageOf _⟩
    | some _ => contradiction
  · cases e with
    | none => contradiction
    | some pair =>
      obtain ⟨r,tag⟩ := pair
      simp only at hit
      rw [hit.2.2.2.2] at read
      refine ⟨r,actualTag (classify (renameBit (calls p))) tag,rfl,read,?_⟩
      intro T cause
      exact (pathStep (E := T) (stagedCycle c p) (calls p) step).2 _ _ _ alloc rfl cause

set_option maxHeartbeats 4000000 in
theorem lostCannotReportPublished {g x other good cause five l r}
    (run : replica.publish (guarded (pathAdapter (E := Unit) x other good .unacknowledged cause))
      ⟨((g,false),none),.Clear⟩ five = ok (r,l)) : r ≠ .Published := by
  intro bad
  subst r
  cases st : other .Stage <;>
    simp [replica.publish,replica.Latched.Insts.Persist_collections_proof_kernelReplicaPublication.run,
      pathAdapter,st,failAt,replica.failure_at,rememberSpec,bit,classify] at run
  cases a : good 0 <;> simp [a] at run
  cases b : good 1 <;> simp [b] at run
  cases c : good 2 <;> simp [c] at run
  cases five <;> simp at run
  · cases sy : other .SyncStage <;> simp [sy] at run
  cases d : good 3 <;> simp [d] at run
  cases e : good 4 <;> simp [e] at run
  cases sy : other .SyncStage <;> simp [sy] at run

theorem notRenamedOld {s t : Ledger diff} (c : Cycle s) {e}
    (step : cycleStep s (imageOp c .notRenamed) e t) :
    readsImage t.now.world s.now.world.round.bytes := by
  have image := (pathImage c .notRenamed step).2
  cases alloc : cachedNext (roundGen diff s.now.world.round) false <;> rw [alloc] at image
  · exact image.2.2
  · obtain ⟨r,tag,_,read,all⟩ := image
    obtain ⟨l,run,_⟩ := all Unit (fun _ => ())
    unfold pathRun at run
    dsimp only [calls] at run
    have no := lostCannotReportPublished run
    cases r <;> first | exact read | contradiction

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
