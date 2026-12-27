import ReplicaRepairSource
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

def republish {s : Damaged diff} (a : UpdateAfter s)
    (fits : s.recovered.round.bytes.val.length ≤ vecLimit) : UpdateAfter s :=
  ⟨{ a.request with bytes := s.recovered.round.bytes, limit := fits },a.fresh⟩

theorem readUnique {w : World diff} {b : Buffer} (h : readsImage w b) :
    b = w.round.bytes := by
  have eq := h.2 (fun _ => w.round.vote.slots)
  rw [(imageOf w).2,Result.ok.injEq,Option.some.injEq,rawInj] at eq
  apply Slice.ext; exact eq.symm

theorem republishSafety {s t : Damaged diff} {a : UpdateAfter s} {e fits}
    (step : damageStep s (republish a fits) e t) :
    readsImage s.recovered (republish a fits).request.bytes ∧
    t.recovered.round.bytes = s.recovered.round.bytes ∧
    readsImage t.recovered s.recovered.round.bytes ∧
    AG (machine diff) (point t.recovered) (guarantee (machine diff) (version s.recovered)) ∧
    (if survives a.request.kept e then
      robust t.origin ∧ t.edits = [] ∧ s.origin.image.ceiling ≤ t.origin.image.src.first ∧
      ∀ k, k < s.origin.image.ceiling → t.disk k = s.disk k
    else t = s) := by
  have ⟨mon,reading⟩ := damageSafety step
  change readsImage t.recovered (if survives a.request.kept e then
    s.recovered.round.bytes else s.recovered.round.bytes) at reading
  rw [ite_self] at reading
  refine ⟨imageOf _,(readUnique reading).symm,reading,mon.ctl,?_⟩
  obtain ⟨w,_,_,post⟩ := step
  unfold republish at post
  split at post
  · rename_i shown
    rw [ite_eq_left shown]
    exact post.2
  · rename_i hidden
    rw [ite_eq_right hidden]
    exact post.1

theorem republishTotal (s : Damaged diff) (a : UpdateAfter s)
    (fits : s.recovered.round.bytes.val.length ≤ vecLimit) :
    ∃ e t, damageStep s (republish a fits) e t ∧
      readsImage s.recovered (republish a fits).request.bytes ∧
      readsImage t.recovered s.recovered.round.bytes := by
  obtain ⟨e,t,step⟩ := damageTotal s (republish a fits)
  have safe := republishSafety step
  exact ⟨e,t,step,safe.1,safe.2.2.1⟩

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
