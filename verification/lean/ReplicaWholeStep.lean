import ReplicaWholePlan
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

theorem WholeHead.frame {n xs g d base f pre body after}
    (head : WholeHead n xs g d base f pre body) (frame : PreservesOccupied d after) :
    WholeHead n xs g after base f pre body := by
  have same := fun i hi => frame (base+i) (head.occupied i hi)
  refine ⟨head.hist,head.policy,head.whole,head.named,?_,?_⟩
  · intro o
    let prev : Observation d base g.2.1 :=
      ⟨o.fs,o.fault,fun i hi good => (o.healthy i hi good).trans (same i hi),o.budget⟩
    exact head.votes prev
  · intro i hi
    rw [same i hi]
    exact head.occupied i hi

theorem wholePlanSuccess {n xs g d base f header payload}
    (head : WholeHead n xs g d base f header payload)
    (o : Observation d base g.2.1) (tails : List String)
    {es : List RawEntry} (order : es.Perm (baseline xs tails))
    {x pre} (planned : planAfterOpen es o.rows f .whole = ok (some (x,pre))) :
    cachedNext g false = some x.1 ∧ x.1.val = n+1 ∧ x.2 = (g.2.1,UnitKind.whole) ∧
    raw pre.val = ReplicaName.name x := by
  rcases wholePlanSpec head o tails order .whole with ⟨_,no⟩ | ⟨y,b,plan,alloc,num,kind,named,_⟩
  · simp [planned] at no
  · have eq := planned.symm.trans plan
    rw [Result.ok.injEq,Option.some.injEq,Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl⟩ := eq
    exact ⟨alloc,num,kind,named⟩

theorem wholeStep {n xs g d oldBase f header payload}
    (head : WholeHead n xs g d oldBase f header payload)
    (o : Observation d oldBase g.2.1) (tails : List String)
    {es : List RawEntry} (order : es.Perm (baseline xs tails))
    {x pre} (planned : planAfterOpen es o.rows f .whole = ok (some (x,pre)))
    {body a attempt base other r disk}
    (enc : replica.seal_trailer pairAdapter f pre body = ok a)
    (run : replica.publish (diskPublisher pre body (Array.to_slice a) attempt base other)
      d x.2.1 = ok (r,disk)) (kept removed : Bool)
    (visibility : firstVisible kept r = kept) :
    let cut := cacheCut xs n x kept removed r
    (kept = true → WholeHead cut.1 cut.2 x disk base f pre body) ∧
    (kept = false → WholeHead cut.1 cut.2 g disk oldBase f header payload) := by
  intro cut
  obtain ⟨alloc,_,kind,named⟩ := wholePlanSuccess head o tails order planned
  have policy : ∀ y ∈ xs, y.2.1 = x.2.1 := by
    intro y hy
    rw [kind]; exact head.policy y hy
  have state := (diskCacheStep head.hist x alloc run kept removed).2
  have hist := (reopenCut head.hist x alloc policy r kept removed state [] (.refl _)).1
  simp only [selectedHead,visibility] at hist
  constructor
  · intro seen
    rw [ite_eq_left seen] at hist
    have accepted : r ≠ .Rejected := by rintro rfl; simp [firstVisible,seen] at visibility
    have uniform : ∀ y ∈ cut.2, y.2.1 = x.2.1 := by
      intro y mem
      have inside : y ∈ x::xs := by
        cases r <;> cases removed <;> simp [cut,cacheCut,seen] at mem ⊢ <;> grind
      rcases List.mem_cons.mp inside with rfl | m
      · rfl
      · exact policy _ m
    exact headFromSequence hist uniform (by rw [kind]) named enc (publishSequence run accepted).1
  · intro lost
    have eq : cut = (n,xs) := by
      cases r <;> simp_all [cut,cacheCut,firstVisible]
    rw [eq]
    exact head.frame (publicationFrame run)

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
