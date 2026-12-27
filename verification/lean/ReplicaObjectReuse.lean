import ReplicaLateWrites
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

-- Epochs are ghost object lifetimes, never stored in the file.
abbrev Lifetimes := Nat → Nat

inductive Held (k e : Nat) : Lifetimes → DiskBytes → Prop where
  | capture {t : Lifetimes} {d : DiskBytes} (live : d k ≠ none) (id : e = t k) :
      Held k e t d
  | writes {t d d'} (prev : Held k e t d) (steps : AttemptsFrom d d') : Held k e t d'
  | unlink {t d} (prev : Held k e t d) (j : Nat) :
      Held k e (Function.update t j (t j + 1)) (Function.update d j none)

theorem heldLiveOrOlder {k e t d} (h : Held k e t d) :
    e < t k ∨ (e = t k ∧ d k ≠ none) := by
  induction h with
  | capture live id => exact .inr ⟨id,live⟩
  | writes _ steps ih =>
    exact ih.imp_right fun x => ⟨x.1, occupiedPersists steps x.2⟩
  | unlink _ j ih =>
    by_cases eq : k = j
    · subst j
      left
      rw [Function.update_self]
      rcases ih with lt | ⟨rfl,_⟩ <;> omega
    · simpa only [Function.update_of_ne eq] using ih

abbrev Objects := Nat → DiskBytes
def visibleObjects (t : Lifetimes) (o : Objects) : DiskBytes := fun k => o k (t k)
def completeObject (o : Objects) (k e : Nat) (b : ByteWrite.Bytes) : Objects :=
  Function.update o k (Function.update (o k) e (some b))

inductive Completions (t : Lifetimes) (start : DiskBytes) (o : Objects) : Objects → Prop where
  | nil : Completions t start o o
  | write {p k e} (prev : Completions t start o p) (handle : Held k e t start)
      (b : ByteWrite.Bytes) : Completions t start o (completeObject p k e b)

theorem projectCompletions {t start o p} (h : Completions t start o p) :
    LateWrites start (visibleObjects t o) (visibleObjects t p) := by
  induction h with
  | nil => exact .quiet
  | @write q k e _ handle b ih =>
    rcases heldLiveOrOlder handle with lt | ⟨rfl,used⟩
    · have stale : visibleObjects t (completeObject q k e b) = visibleObjects t q := by
        funext j
        by_cases eq : j = k
        · subst j
          simp [visibleObjects, completeObject, Function.update_of_ne (Ne.symm lt.ne)]
        · simp [visibleObjects, completeObject, Function.update_of_ne eq]
      rwa [stale]
    · have current : visibleObjects t (completeObject q k (t k) b) =
          Function.update (visibleObjects t q) k (some b) := by
        funext j
        by_cases eq : j = k
        · subst j; simp [visibleObjects, completeObject]
        · simp [visibleObjects, completeObject, Function.update_of_ne eq]
      rw [current]
      exact .land ih used b
theorem reusedPrefixVote {pre body a attempt base start five phase disk f}
    (kind : UnitKind) (named : raw pre.val = ReplicaName.name (firstGen five kind))
    (enc : replica.seal_trailer pairAdapter f pre body = ok a)
    (run : FirstPrefix pre body (Array.to_slice a) attempt base start five phase disk)
    (pending : Bool) (tails : List String) {es : List RawEntry}
    (order : es.Perm (baseline ((firstNamespace (firstGen five kind) disk pending phase).map Prod.fst) tails))
    (fs : Inodes) (fault : Nat → ReplicaSize.Row)
    {t o p} (before : visibleObjects t o = disk) (late : Completions t start o p)
    (stable : prefixVisible pending phase = true → ∀ i, i < (width five).val → base+i ∉ fs.bad →
      (fs.stored (base+i)).map (fun v => v.val) = visibleObjects t p (base+i))
    (budget : prefixVisible pending phase = true → 2 * localFaults fs base five < (width five).val) :
    let seen := prefixVisible pending phase
    createPermitted es = ok (!seen) ∧
    replica.try_newest decimalProducer ⟨es,none,∅⟩ =
      ok (.Ok (if seen then some (firstGen five kind) else none)) ∧
    (seen = true → EnvelopeRead five (manifestRows fs base five fault) f pre body) := by
  have lifted := projectCompletions late
  rw [before] at lifted
  exact latePrefixVote kind named enc run pending tails order fs fault lifted stable budget

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
