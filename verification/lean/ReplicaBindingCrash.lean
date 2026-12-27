import ReplicaObjectReuse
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

-- A directory entry can be absent or bind one lifetime. Keep intermediate
-- candidates as well as the endpoints between successful directory syncs.
abbrev EntryHistory := Nat → List (Option Nat)
def stageBarrier (t : Lifetimes) : EntryHistory := fun k => [some (t k)]

inductive DirTrace (base n : Nat) (t : Lifetimes) : EntryHistory → Prop where
  | synced : DirTrace base n t (stageBarrier t)
  | edit {h} (prior : DirTrace base n t h) (k : Nat)
      (outside : k < base ∨ base+n ≤ k) (entry : Option Nat) :
      DirTrace base n t (Function.update h k (entry :: h k))
  | flush {h} (prior : DirTrace base n t h) :
      DirTrace base n t (fun k => (h k).take 1)

theorem bindingPinned {base n t h} (trace : DirTrace base n t h)
    {i : Nat} (hi : i < n) : h (base+i) = [some (t (base+i))] := by
  induction trace with
  | synced => rfl
  | edit _ k outside _ ih => rwa [Function.update_of_ne (by omega)]
  | flush _ ih => simp [ih]

def reopenObjects (binding : Nat → Option Nat) (p : Objects) : DiskBytes :=
  fun k => (binding k).bind (p k)

theorem reopenedSlots {base n t h} (trace : DirTrace base n t h)
    {binding : Nat → Option Nat} (crash : ∀ k, binding k ∈ h k)
    (p : Objects) {i : Nat} (hi : i < n) :
    reopenObjects binding p (base+i) = visibleObjects t p (base+i) := by
  have sel := crash (base+i)
  rw [bindingPinned trace hi,List.mem_singleton] at sel
  simp [reopenObjects,sel,visibleObjects]
theorem bindingPrefixVote {pre body a attempt base start five phase disk f}
    (kind : UnitKind) (named : raw pre.val = ReplicaName.name (firstGen five kind))
    (enc : replica.seal_trailer pairAdapter f pre body = ok a)
    (run : FirstPrefix pre body (Array.to_slice a) attempt base start five phase disk)
    (pending : Bool) (tails : List String) {es : List RawEntry}
    (order : es.Perm (baseline ((firstNamespace (firstGen five kind) disk pending phase).map Prod.fst) tails))
    (fs : Inodes) (fault : Nat → ReplicaSize.Row)
    {t o p} (before : visibleObjects t o = disk) (late : Completions t start o p)
    {h binding} (history : prefixVisible pending phase = true → DirTrace base (width five).val t h)
    (crash : ∀ k, binding k ∈ h k)
    (stable : prefixVisible pending phase = true → ∀ i, i < (width five).val → base+i ∉ fs.bad →
      (fs.stored (base+i)).map (fun v => v.val) = reopenObjects binding p (base+i))
    (budget : prefixVisible pending phase = true → 2 * localFaults fs base five < (width five).val) :
    let seen := prefixVisible pending phase
    createPermitted es = ok (!seen) ∧
    replica.try_newest decimalProducer ⟨es,none,∅⟩ =
      ok (.Ok (if seen then some (firstGen five kind) else none)) ∧
    (seen = true → EnvelopeRead five (manifestRows fs base five fault) f pre body) := by
  refine reusedPrefixVote kind named enc run pending tails order fs fault before late ?_ budget
  intro seen i hi good
  exact (stable seen i hi good).trans (reopenedSlots (history seen) crash p hi)

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
