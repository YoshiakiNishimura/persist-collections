import ReplicaSameDir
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

variable {live : Nat → Prop} {d : Storage}

/-- Successful source resolution and the subsequent read via the new link. -/
def RelativeLink (root : DirStore) (fd : Nat) (initial : Nat → Item)
    (path old : Nat) (expected : Size) (attempt : FileAttempt) :=
  ∃ (during : DirStore) (obj : Target) (privateNames : Children) (later : Staging),
    DirSteps fd root during ∧ (root.children fd path).map Target.id = some old ∧
    during.children fd path = some obj ∧ privateNames path = some obj ∧
    WhileOpen obj.id ⟨privateNames,initial⟩ later ∧
    boundedLoad ((privateNames path).bind fun t => later.bytes t.id) expected attempt.loaded

theorem relativeLoad {root fd initial path old expected attempt}
    (link : RelativeLink root fd initial path old expected attempt) :
    boundedLoad (initial old) expected attempt.loaded := by
  obtain ⟨during,obj,names,later,held,prior,src,dst,stable,read⟩ := link
  rw [relativeLookup held] at src
  rw [src,Option.map_some,Option.some.injEq] at prior
  rw [dst,Option.bind_some] at read
  rw [handleContent stable] at read
  rw [← prior]
  exact read

theorem relativeInitial {b : Blocks live d.five} {initial fresh p os n}
    {root : DirStore} {fd : Nat} {xs : List DiskEdit}
    (reads : ∀ i x, xs[i]? = some x → ∀ hn hx j, j < (width d.five).val →
      (d.attempts (n+i) j).linked = true →
      RelativeLink root fd initial (b.name (n+i) j) (b.old (n+i) j)
        (partFrame fresh p os (n+i) x hn hx).len (d.attempts (n+i) j)) :
    InitialReads (d := d) b initial fresh p os n xs := by
  induction xs generalizing n with
  | nil => trivial
  | cons x xs ih =>
    rw [InitialReads]
    refine ⟨fun hn hx j hj yes => relativeLoad (reads 0 x rfl hn hx j hj yes),ih ?_⟩
    intro i y hit
    rw [show n+1+i = n+(i+1) by omega]
    exact reads (i+1) y (by simpa using hit)

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
