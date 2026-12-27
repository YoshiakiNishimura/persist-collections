import ReplicaFirstVote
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

theorem localCount (out : Nat → ByteWrite.Bytes) (fs : Inodes) (base : Nat)
    (fault : Nat → ReplicaSize.Row) (i count : Nat)
    (healthy : ∀ j, i ≤ j → j < i+count → base+j ∉ fs.bad →
      (fs.stored (base+j)).map (fun v => v.val) = some (out j)) :
    faults out i ((List.range' i count).map (observedRows fs (fun j => base+j) fault)) ≤
      ((List.range' i count).map (fun j => fs.mark (base+j))).count true := by
  induction count generalizing i with
  | zero => simp [faults]
  | succ n ih =>
    have tail := ih (i+1) (fun j l h => healthy j (by omega) (by omega))
    rw [List.range'_succ,List.map_cons,List.map_cons,faults,List.count_cons]
    by_cases bad : base+i ∈ fs.bad
    · simp only [Inodes.mark,decide_eq_true bad] at *
      split <;> simp at tail ⊢ <;> omega
    · obtain ⟨file,stored,eq⟩ := Option.map_eq_some_iff.mp (healthy i le_rfl (by omega) bad)
      have obs := (fs.stable _ bad).trans stored
      have good : intact (out i) (observedRows fs (fun j => base+j) fault i) := by
        exact ⟨file,by simp [observedRows,bad,obs],eq,fileSize file,
          by simp [observedRows,bad,obs],by simp [fileSize,eq]⟩
      rw [ite_eq_left good]
      omega

def localFaults (fs : Inodes) (base : Nat) (five : Bool) :=
  ((List.range (width five).val).map (fun j => fs.mark (base+j))).count true

theorem localPrefixVote {pre body a attempt base start five phase disk f}
    (kind : UnitKind) (named : raw pre.val = ReplicaName.name (firstGen five kind))
    (enc : replica.seal_trailer pairAdapter f pre body = ok a)
    (run : FirstPrefix pre body (Array.to_slice a) attempt base start five phase disk)
    (pending : Bool) (tails : List String) {es : List RawEntry}
    (order : es.Perm (baseline ((firstNamespace (firstGen five kind) disk pending phase).map Prod.fst) tails))
    (fs : Inodes) (fault : Nat → ReplicaSize.Row)
    (stable : prefixVisible pending phase = true → ∀ i, i < (width five).val → base+i ∉ fs.bad →
      (fs.stored (base+i)).map (fun v => v.val) = disk (base+i))
    (budget : prefixVisible pending phase = true → 2 * localFaults fs base five < (width five).val) :
    let seen := prefixVisible pending phase
    createPermitted es = ok (!seen) ∧
    replica.try_newest decimalProducer ⟨es,none,∅⟩ =
      ok (.Ok (if seen then some (firstGen five kind) else none)) ∧
    (seen = true → EnvelopeRead five (manifestRows fs base five fault) f pre body) := by
  obtain ⟨retry,scan,_⟩ := prefixRestart kind named enc run pending tails order
  refine ⟨retry,scan,?_⟩
  intro seen
  have seq := visibleSequence run seen
  let writes := fun i => output (attempt i) pre body (Array.to_slice a)
  have healthy : ∀ i, 0 ≤ i → i < 0+(width five).val → base+i ∉ fs.bad →
      (fs.stored (base+i)).map (fun v => v.val) = some (writes i) := by
    intro i _ hi good
    have lt : i < (width five).val := by omega
    rw [stable seen i lt good]
    have actual := sequenceWire enc seq i lt
    have success := (sequenceStore seq).2.1 i lt
    obtain ⟨rest,exec,flags⟩ := completedSpec (attempt i) pre body (Array.to_slice a)
    obtain ⟨create,sync⟩ := flags success
    rw [create,sync,success] at exec
    have stage : Staged f pre body (writes i) := ⟨a,(attempt i).events,rest,enc,exec⟩
    rw [← stagedWire stage] at actual
    cases e : disk (base+i) <;> simp [e,rawInj] at actual ⊢
    exact actual
  have bound := localCount writes fs base fault 0 (width five).val healthy
  rw [← List.range_eq_range'] at bound
  have live := (cacheInvariant (firstCache five kind)).1
  refine sequenceVote live (firstGen five kind) (by simp) named enc seq _ (by simp [manifestRows,firstGen]) ?_
  rw [show (manifestRows fs base five fault).length = (width five).val by simp [manifestRows]]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 bound) (budget seen)

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
