import ReplicaWholeSwitch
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

structure WholeHead (n : Nat) (xs : List Gen) (g : Gen) (disk : DiskBytes)
    (base : Nat) (f : PairDigest) (pre body : Buffer) : Prop where
  hist : CacheHistory n xs g false
  policy : ∀ y ∈ xs, y.2.1 = g.2.1
  whole : g.2.2 = .whole
  named : raw pre.val = ReplicaName.name g
  votes : ∀ o : Observation disk base g.2.1, EnvelopeRead g.2.1 o.rows f pre body
  occupied : ∀ i, i < (width g.2.1).val → disk (base+i) ≠ none

theorem WholeHead.number {n xs g d base f pre body}
    (head : WholeHead n xs g d base f pre body) : g.1.val = n := by
  obtain ⟨live,scan⟩ := cacheInvariant head.hist
  obtain ⟨x,actual,top⟩ := currentNumber live
  rw [scan rfl,Result.ok.injEq,Option.some.injEq] at actual
  exact actual.symm ▸ top

theorem WholeHead.opened {n xs g d base f pre body}
    (head : WholeHead n xs g d base f pre body) (o : Observation d base g.2.1)
    (tails : List String) {es : List RawEntry} (order : es.Perm (baseline xs tails)) :
    openWhole es o.rows f = ok (some (g,raw body.val)) := by
  apply selectedWholeRead head.whole _ head.named (head.votes o)
  rw [decimalProducerEq,kernelOrder order,← decimalProducerEq]
  exact scanBaseline head.hist head.policy tails

theorem wholePlanSpec {n xs g d base f pre body}
    (head : WholeHead n xs g d base f pre body) (o : Observation d base g.2.1)
    (tails : List String) {es : List RawEntry} (order : es.Perm (baseline xs tails))
    (kind : UnitKind) :
    (n = U64.max ∧ planAfterOpen es o.rows f kind = ok none) ∨
    (∃ x b, planAfterOpen es o.rows f kind = ok (some (x,b)) ∧
      cachedNext g false = some x.1 ∧ x.1.val = n+1 ∧ x.2 = (g.2.1,kind) ∧
      raw b.val = ReplicaName.name x ∧ checkedName b = ok (some x)) := by
  have opened := head.opened o tails order
  cases next : cachedNext g false with
  | none =>
    have max := (cacheBlocked head.hist).mp next
    exact .inl ⟨by simpa using max,by simp [planAfterOpen,opened,allocateAfter,next]⟩
  | some i =>
    obtain ⟨live,scan⟩ := cacheInvariant head.hist
    have fresh := (nextSpec live).2 i (by rw [cachedEq (scan rfl),next])
    let x : Gen := (i,g.2.1,kind)
    obtain ⟨bytes,b,rendered,typed,named,check⟩ :=
      renderedBuffer x (by change i.val ≠ 0; omega)
    rw [renderEq,Result.ok.injEq] at rendered
    subst bytes
    refine .inr ⟨x,b,?_,rfl,fresh,rfl,named,check⟩
    have alloc : allocateAfter g false kind = some x := by rw [allocateAfter,next]; rfl
    simp [planAfterOpen,opened,alloc,typed]

theorem headFromSequence {n xs g d base f pre body a attempt before}
    (hist : CacheHistory n xs g false)
    (policy : ∀ y ∈ xs, y.2.1 = g.2.1) (whole : g.2.2 = .whole)
    (named : raw pre.val = ReplicaName.name g)
    (enc : replica.seal_trailer pairAdapter f pre body = ok a)
    (seq : DiskSequence pre body (Array.to_slice a) attempt base before (width g.2.1).val d) :
    WholeHead n xs g d base f pre body := by
  obtain ⟨live,scan⟩ := cacheInvariant hist
  refine ⟨hist,policy,whole,named,?_,?_⟩
  · exact observedSequence live g (newestMember (scan rfl)) named enc seq (fun _ _ => rfl)
  · intro i hi
    rw [priorBytes seq i hi]
    simp

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
