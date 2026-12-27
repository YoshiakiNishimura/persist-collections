import ReplicaRecycle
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

-- A detached replacement may differ from the directory held during the sweep.
inductive Detach (old active : DirKey) (s : StageFS) : Option DirKey → StageFS → Prop where
  | incomplete {t} (prefixRun : Retirement (some old) active s t) : Detach old active s none t
  | removed {checked : StageFS}
      (guarded : retireGuard (some old) active s.named = some old)
      (sweep : PinnedSweep old s checked) (verified : checked.named = some old)
      (actual : DirKey) (empty : checked.dirs actual = fun _ => none) :
      Detach old active s (some actual) {checked with named := none}

theorem detachFrame {old active s actual t} (trace : Detach old active s actual t) :
    t.view active = s.view active ∧
    (actual = some old → old ≠ active ∧ t.named = none ∧ t.dirs old = fun _ => none) := by
  cases trace with
  | incomplete ret => exact ⟨retireFrame ret,by simp⟩
  | @removed checked guard sweep verified key empty =>
    have frame := retireFrame (Retirement.sweep guard sweep)
    refine ⟨frame,?_⟩
    intro eq
    cases eq
    simp [retireGuard] at guard
    exact ⟨by grind,rfl,empty⟩

variable {diff : Bool}

def canRelease (w u : World diff) (old : DirKey) (actual : Option DirKey) : Bool :=
  decide (actual = some old ∧ roundGen diff w.round ∉ u.generations)

theorem absentIff {w u : World diff} {q : Request w} {result tag}
    (hit : observed q (some (result,tag)) u) :
    roundGen diff w.round ∉ u.generations ↔ result = .Published ∧ q.removed = true := by
  have member := newestMember ((cacheInvariant (crashInvariant w.history).2.1).2 rfl)
  unfold observed at hit
  cases alloc : cachedNext (roundGen diff w.round) false <;> rw [alloc] at hit <;> try contradiction
  simp only at hit
  rw [hit.2.2.1]
  unfold roundGen at member
  cases result <;> cases keep : q.kept <;> cases gone : q.removed <;>
    simp [cacheCut,member,roundGen]

theorem releaseSpec {w u : World diff} {q : Request w} {result tag old active s actual t}
    (hit : observed q (some (result,tag)) u) (trace : Detach old active s actual t) :
    (canRelease w u old actual = true ↔
      actual = some old ∧ result = .Published ∧ q.removed = true) ∧
    t.view active = s.view active ∧
    (canRelease w u old actual = true →
      old ≠ active ∧ t.named = none ∧ t.dirs old = fun _ => none) := by
  have frame := detachFrame trace
  exact ⟨by simp only [canRelease,decide_eq_true_eq,absentIff hit],frame.1,
    fun h => frame.2 (of_decide_eq_true h).1⟩

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
