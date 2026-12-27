import ReplicaDriver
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

abbrev Action (diff : Bool) := (w : World diff) → Request w
abbrev Log (diff : Bool) := List (Event × World diff)

inductive Matches : World diff → List (Action diff) → Log diff → World diff → Prop where
  | nil (w) : Matches w [] [] w
  | cons {w u v event rest log} {act : Action diff}
      (hit : observed (act w) event u) (tail : Matches u rest log v) :
      Matches w (act :: rest) ((event,u) :: log) v

def SafeFrom (w u : World diff) :=
  Reach (machine diff) (point w) (point u) ∧ w.last ≤ u.last ∧
  Above (version u) (version w) ∧ guarantee (machine diff) (version w) (point u)

theorem concatenate {w u v : World diff}
    (first : Reach (machine diff) (point w) (point u))
    (rest : Reach (machine diff) (point u) (point v)) :
    SafeFrom w v :=
  repeatedCuts (.tail (.tail .refl first) rest)

def SuffixSafe (w : World diff) : Log diff → Prop
  | [] => True
  | (_,u)::rest => SafeFrom w u ∧ (∀ e v, (e,v) ∈ rest → SafeFrom u v) ∧ SuffixSafe u rest

theorem program (w : World diff) (actions : List (Action diff)) :
    ∃ log v, Matches w actions log v ∧ log.length = actions.length ∧ SafeFrom w v ∧
      SuffixSafe w log ∧ ∀ event u, (event,u) ∈ log → SafeFrom w u := by
  induction actions generalizing w with
  | nil =>
    exact ⟨[],w,.nil w,rfl,repeatedCuts .refl,by trivial,by simp⟩
  | cons act rest ih =>
    obtain ⟨event,u,hit,path⟩ := total (act w)
    obtain ⟨log,v,tail,len,final,suffix,all⟩ := ih u
    refine ⟨(event,u)::log,v,.cons hit tail,by simp [len],concatenate path final.1,
      ⟨concatenate path .refl,all,suffix⟩,?_⟩
    intro e z mem
    rcases List.mem_cons.mp mem with eq|later
    · cases eq
      exact concatenate path .refl
    · exact concatenate path (all e z later).1

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
