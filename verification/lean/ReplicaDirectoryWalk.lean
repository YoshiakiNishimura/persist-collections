import ReplicaPlannedRead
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
open MigrationCTL.Phase

-- Each successful read consumes one entry. A nonempty remainder is not EOF.
inductive DirectoryWalk : List RawEntry → List RawEntry → List RawEntry → Prop where
  | stop (rest) : DirectoryWalk rest [] rest
  | take {left right out rest} (x : RawEntry)
      (next : DirectoryWalk (left ++ right) out rest) :
      DirectoryWalk (left ++ x :: right) (x :: out) rest

namespace DirectoryWalk
variable {entries out rest : List RawEntry}

theorem account (walk : DirectoryWalk entries out rest) :
    (out ++ rest).Perm entries := by
  induction walk with
  | stop => exact .refl _
  | take x _ ih => exact (ih.cons x).trans List.perm_middle.symm

theorem progress (walk : DirectoryWalk entries out rest) :
    out.length + rest.length = entries.length ∧
    (out.length = entries.length ↔ rest = []) := by
  have count := walk.account.length_eq
  rw [List.length_append] at count
  exact ⟨count,by rw [← List.length_eq_zero_iff]; omega⟩

theorem complete : DirectoryWalk entries out [] ↔ out.Perm entries := by
  constructor
  · intro h
    simpa using h.account
  · intro perm
    induction out generalizing entries with
    | nil =>
      have empty := perm.length_eq
      simp at empty
      subst entries
      exact .stop []
    | cons x xs ih =>
      obtain ⟨left,right,rfl⟩ := List.append_of_mem (perm.mem_iff.mp List.mem_cons_self)
      exact .take x (ih (perm.trans List.perm_middle).cons_inv)


open ReplicaDecimal

-- The adapter normalizes a failed item to an invalid entry. Error code
-- zero abstracts the OS error, not the number of successfully read entries.
theorem interrupted (walk : DirectoryWalk entries out rest) (after : List RawEntry) :
    out.length ≤ entries.length ∧
    replica.try_newest decimalProducer ⟨out ++ (none,false)::after,none,∅⟩ = ok (.Err 0) := by
  have size := walk.progress.1
  refine ⟨by omega,?_⟩
  exact invalidStopsScan (e := (none,false)) (by rfl) (out ++ after) List.perm_middle

theorem restart {s : WholeState} (head : s.Valid) {tails : List String}
    (walk : DirectoryWalk (baseline s.entries tails) out [])
    (o : Observation s.disk s.base s.current.2.1) :
    replica.try_newest decimalProducer ⟨out,none,∅⟩ = ok (.Ok (some s.current)) ∧
    openWhole out o.rows s.digest = ok (some (s.current,raw s.body.val)) := by
  have order := complete.mp walk
  refine ⟨?_,WholeHead.opened head o tails order⟩
  rw [decimalProducerEq,kernelOrder order,← decimalProducerEq]
  exact scanBaseline (WholeHead.hist head) (WholeHead.policy head) tails


theorem recovered {s : WholeState} {w p side last attrs decode}
    (safe : SafeOpen s.entries s.disk s.base s.current.2.1 s.digest w p side last attrs decode)
    {tails : List String} (walk : DirectoryWalk (baseline s.entries tails) out [])
    (later : Observation s.disk s.base s.current.2.1) :
    let v := MigrationCTL.version w side
    decodeWhole out later.rows s.digest decode v.number = ok (some (attrs side,v)) ∧
    v.value.Valid ∧ Above v last ∧ AG engine (w,p,recovered side) (guarantee engine last) :=
  safe tails out (complete.mp walk) later

end DirectoryWalk
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
