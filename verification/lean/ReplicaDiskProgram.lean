import ReplicaPhysicalStep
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

abbrev DiskAction (diff : Bool) := (s : Backed diff) → Input s
abbrev DiskLog (diff : Bool) := List (Event × Backed diff)

inductive DiskMatches : Backed diff → List (DiskAction diff) → DiskLog diff → Backed diff → Prop where
  | nil (s) : DiskMatches s [] [] s
  | cons {s u v event rest log} {act : DiskAction diff}
      (hit : observed (act s).toRequest event u.world) (tail : DiskMatches u rest log v) :
      DiskMatches s (act :: rest) ((event,u) :: log) v

def SafeDisk (s u : Backed diff) := ExtendsDisk s u ∧ SafeFrom s.world u.world

theorem diskTrans {s u v : Backed diff} (left : SafeDisk s u) (right : SafeDisk u v) :
    SafeDisk s v := by
  refine ⟨⟨?_,le_trans left.1.2 right.1.2⟩,concatenate left.2.1 right.2.1⟩
  intro k hk
  exact (right.1.1 k (lt_of_lt_of_le hk left.1.2)).trans (left.1.1 k hk)

theorem retainedImage {s u : Backed diff} (safe : SafeDisk s u) :
    ∃ old : DiskImage diff s.world.round, old.base.bytes = u.image.base.bytes ∧
      old.base.folder = s.image.base.folder ∧
      (∀ bad damage, observeRound old.base s.world.round bad damage =
        observeRound s.image.base s.world.round bad damage) ∧
      ∀ bad fault j, j < (width s.world.round.store.five).val →
        manifestResponse old.base old.src.first bad fault j =
          manifestResponse s.image.base s.image.src.first bad fault j := by
  exact ⟨carry s.image safe.1.1,rfl,rfl,observePreserved s.image safe.1.1,
    carryRows s.image safe.1.1⟩

def DiskSuffix (s : Backed diff) : DiskLog diff → Prop
  | [] => True
  | (_,u)::rest => SafeDisk s u ∧ (∀ e v, (e,v) ∈ rest → SafeDisk u v) ∧ DiskSuffix u rest

theorem diskProgram (s : Backed diff) (actions : List (DiskAction diff)) :
    ∃ log v, DiskMatches s actions log v ∧ log.length = actions.length ∧ SafeDisk s v ∧
      DiskSuffix s log ∧ ∀ event u, (event,u) ∈ log → SafeDisk s u := by
  induction actions generalizing s with
  | nil =>
    exact ⟨[],s,.nil s,rfl,⟨⟨fun _ _ => rfl,le_rfl⟩,repeatedCuts .refl⟩,by trivial,by simp⟩
  | cons act rest ih =>
    obtain ⟨event,u,hit,extendsDisk,path⟩ := physicalStep s (act s)
    have first : SafeDisk s u := ⟨extendsDisk,concatenate path .refl⟩
    obtain ⟨log,v,tail,len,final,suffix,all⟩ := ih u
    refine ⟨(event,u)::log,v,.cons hit tail,by simp [len],diskTrans first final,
      ⟨first,all,suffix⟩,?_⟩
    intro e z mem
    rcases List.mem_cons.mp mem with eq|later
    · cases eq; exact first
    · exact diskTrans first (all e z later)

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
