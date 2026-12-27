import ReplicaPathImage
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
def lostRun {s : Ledger diff} (c : Cycle s) (head : Word) (cause : replica.Barrier → E) :=
  pathRun (pathCycle c .unacknowledged).cycle.request.toRequest head
    .unacknowledged cause

theorem lostImage {s : Ledger diff} (c : Cycle s) (cause : replica.Barrier → E) (b : Bool) {head}
    (alloc : cachedNext (roundGen diff s.now.world.round) false = some head) :
    ∃ t e r l, cycleStep s (imageOp c (.replyLost b)) e t ∧
      SafeFrom s.now.world t.now.world ∧ ReaderSafe s t ∧
      lostRun c head cause = ok (r,l) ∧ actualEvent .Lost e = some (r,l.inner.2) ∧
      reuse l = ok (allowed r) ∧ r ≠ .Published ∧
      readsImage t.now.world (if firstVisible b r then c.request.bytes else s.now.world.round.bytes) := by
  obtain ⟨e,t,step,safe,_⟩ := cycleTotal s (imageOp c (.replyLost b))
  obtain ⟨readers,image⟩ := pathImage c (.replyLost b) step
  rw [alloc] at image
  obtain ⟨r,tag,ev,read,all⟩ := image
  obtain ⟨l,run,eq,guard⟩ := all E cause
  obtain ⟨_,unitRun,_⟩ := all Unit (fun _ => ())
  subst tag
  refine ⟨t,e,r,l,step,safe,readers,run,ev,guard,?_,read⟩
  unfold pathRun at unitRun
  dsimp only [calls] at unitRun
  exact lostCannotReportPublished unitRun

theorem pairedImages {s : Ledger diff} (c : Cycle s) (cause : replica.Barrier → E) {head}
    (alloc : cachedNext (roundGen diff s.now.world.round) false = some head) :
    ∃ r l, lostRun c head cause = ok (r,l) ∧ r ≠ .Published ∧ reuse l = ok (allowed r) ∧
      ∀ b : Bool, ∃ t e, cycleStep s (imageOp c (.replyLost b)) e t ∧
        SafeFrom s.now.world t.now.world ∧ ReaderSafe s t ∧
        actualEvent .Lost e = some (r,l.inner.2) ∧
        readsImage t.now.world (if firstVisible b r then c.request.bytes else s.now.world.round.bytes) := by
  obtain ⟨_,_,r,l,_,_,_,run,_,guard,no,_⟩ := lostImage c cause false alloc
  refine ⟨r,l,run,no,guard,?_⟩
  intro b
  obtain ⟨t,e,u,v,step,safe,rs,other,ev,_,_,read⟩ := lostImage c cause b alloc
  rw [run,Result.ok.injEq,Prod.mk.injEq] at other
  obtain ⟨rfl,rfl⟩ := other
  exact ⟨t,e,step,safe,rs,ev,read⟩

theorem uncertainImages {s : Ledger diff} (c : Cycle s) (cause : replica.Barrier → E)
    {head l} (alloc : cachedNext (roundGen diff s.now.world.round) false = some head)
    (lost : lostRun c head cause = ok (.Uncertain,l)) :
    reuse l = ok false ∧ ∀ b : Bool, ∃ t e,
      cycleStep s (imageOp c (.replyLost b)) e t ∧
      SafeFrom s.now.world t.now.world ∧ ReaderSafe s t ∧
      actualEvent .Lost e = some (.Uncertain,l.inner.2) ∧
      readsImage t.now.world (if b then c.request.bytes else s.now.world.round.bytes) := by
  obtain ⟨r,v,run,_,guard,both⟩ := pairedImages c cause alloc
  rw [lost,Result.ok.injEq,Prod.mk.injEq] at run
  obtain ⟨rfl,rfl⟩ := run
  exact ⟨guard,both⟩

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
