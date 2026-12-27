import ReplicaRawCTL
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

theorem sameHead {u v : World diff} (listing : u.generations = v.generations) :
    roundGen diff u.round = roundGen diff v.round := by
  have a := (cacheInvariant (crashInvariant u.history).2.1).2 rfl
  have b := (cacheInvariant (crashInvariant v.history).2.1).2 rfl
  rw [listing,b,Result.ok.injEq,Option.some.injEq] at a
  exact a.symm

theorem sameVersion {w u v : World diff} {q : Request w} {a b}
    (left : observed q a u) (right : observed q b v) :
    a = b ∧ u.last = v.last ∧ version u = version v := by
  obtain ⟨event,last,listing,bytes⟩ := eventUnique left right
  have head : u.round.head = v.round.head := congrArg Prod.fst (sameHead listing)
  exact ⟨event,last,by simp [version,head,bytes]⟩

def MonotoneRead (w u : World diff) :=
  w.last ≤ u.last ∧ Above (version u) (version w)

theorem observedMonotone {w u : World diff} {q : Request w} {event}
    (hit : observed q event u) : MonotoneRead w u := by
  obtain ⟨e,v,other,path⟩ := total q
  obtain ⟨_,last,eq⟩ := sameVersion hit other
  have sound : SafeFrom w v := concatenate path .refl
  unfold MonotoneRead
  rw [last,eq]
  exact ⟨sound.2.1,sound.2.2.1⟩

theorem MonotoneRead.trans {w u v : World diff}
    (a : MonotoneRead w u) (b : MonotoneRead u v) : MonotoneRead w v :=
  ⟨le_trans a.1 b.1,chain b.2 a.2⟩

theorem MonotoneRead.ctl {w u : World diff} (h : MonotoneRead w u) :
    AG (machine diff) (point u) (guarantee (machine diff) (version w)) := by
  refine RepeatedRecoveryCTL.global (machine diff) (x := point u) ?_ h.2
  exact (RecoveryCTL.member (protocol u) () (recovered (version u).value)).mpr
    ⟨Finset.mem_singleton_self _,List.mem_singleton_self _⟩

theorem everyTrace {w v : World diff} {actions log}
    (trace : Matches w actions log v) :
    MonotoneRead w v ∧ ∀ event u, (event,u) ∈ log →
      MonotoneRead w u ∧ MonotoneRead u v ∧
      AG (machine diff) (point u) (guarantee (machine diff) (version w)) := by
  induction trace with
  | nil => exact ⟨⟨le_rfl,RepeatedRecoveryCTL.same _⟩,by simp⟩
  | cons hit _ ih =>
    have first := observedMonotone hit
    refine ⟨first.trans ih.1,?_⟩
    intro event u mem
    rcases List.mem_cons.mp mem with eq|later
    · cases eq; exact ⟨first,ih.1,first.ctl⟩
    · obtain ⟨before,after,_⟩ := ih.2 event u later
      exact ⟨first.trans before,after,(first.trans before).ctl⟩

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
