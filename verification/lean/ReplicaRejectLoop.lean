import ReplicaFinishLoop
import ReplicaRejectedRescan
import ReplicaFinalDetach
import ReplicaRetireRecovery
import ReplicaStatKernel
import ReplicaMetadata
import ReplicaLatchStep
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
namespace HeldRoot

-- After a crash the unsynced private binding can disappear, survive in its
-- current form, or reappear. No choice here adds a public generation.
inductive StageImage where
  | absent
  | current
  | restored

def residue (s : StageFS) (tail : String) : StageImage → List String
  | .absent => []
  | .current => if s.named.isSome then [tail] else []
  | .restored => [tail]

theorem privateResidue {entries after : List RawEntry} (s : StageFS) (tail : String)
    (image : StageImage)
    (walk : DirectoryWalk ((residue s tail image).map stagedDir ++ entries) after []) :
    PrivateChanges entries after :=
  .add (.same entries) _ (DirectoryWalk.complete.mp walk)

theorem rejectedRetry {pre body trailer attempt base other reply start five disk latch}
    (run : replica.publish (guarded (diskReplies pre body trailer attempt base other reply))
      ⟨start,.Clear⟩ five = ok (.Rejected,⟨disk,latch⟩))
    {held first live initial s} (stage : AtStage live (key held) initial s)
    (binding : s.named = Option.map key first)
    (path : Payload → Nat) (events : List SweepEvent)
    (second : Option StatId) (effect : Option DirKey)
    (t : Lifetimes) (newId : Nat) (kind : UnitKind) :
    ∃ removed final good saved,
      finishExec held (some .Rejected) first s path events second effect = ok (removed,final) ∧
      (∀ id, live id → final.bytes id = initial.bytes id) ∧
      replica.publish (jointRecorder (renameAdapter other (replyModel reply)) good t newId)
        (none,[none]) five = ok (.Rejected,saved,[none]) ∧
      (∀ ops : List LaterEdit, jointHistory (saved,[none]) ops none = [none]) ∧
      ∀ tail image tails after,
          DirectoryWalk ((residue final tail image).map stagedDir ++
            firstListing five kind false tails) after [] →
          createPermitted after = ok true ∧
          replica.try_newest decimalProducer ⟨after,none,∅⟩ = ok (.Ok none) := by
  have projection := replyProjection pre body trailer attempt base other reply start five
  rw [run] at projection
  simp [forgetLatch] at projection
  obtain ⟨good,saved,pub,retry⟩ := rejectedRescan projection.symm t newId kind
  obtain ⟨removed,final,finish,_,_,frame,_⟩ :=
    finishPreserves binding stage (some .Rejected) path events second effect
  refine ⟨removed,final,good,saved,finish,frame,pub,fun _ => rfl,?_⟩
  intro tail image tails after walk
  exact (retry [] none (by simp [jointHistory]) tails _ after (.refl _)
    (privateResidue final tail image walk)).2

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
