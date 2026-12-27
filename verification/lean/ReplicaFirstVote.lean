import ReplicaFreshRetry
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

def EnvelopeRead (five : Bool) (rows : List ReplicaSize.Row) (f : PairDigest)
    (pre body : Buffer) : Prop :=
  ∃ (len : Word) (sizes : ReplicaSize.Slots) (slots : Slots) (expected : Size),
    sizes.val = rows.map Prod.fst ∧ slots.val = rows.map (ReplicaSize.gated len) ∧
    len.val = expected.val ∧ replica.majority_size sizes five = ok (some len) ∧
    let s := exactSlots expected slots
    ∃ idx bytes out, replica.majority s five = ok idx ∧ picked s idx = some bytes ∧
      replica.open_sealed pairAdapter f bytes pre = ok (some out) ∧ raw out.val = raw body.val

theorem sequenceVote {pre body a attempt base start disk f}
    {n xs} (live : Live n xs) (g : Gen) (mem : g ∈ xs)
    (named : raw pre.val = ReplicaName.name g)
    (enc : replica.seal_trailer pairAdapter f pre body = ok a)
    (seq : DiskSequence pre body (Array.to_slice a) attempt base start (width g.2.1).val disk)
    (rows : List ReplicaSize.Row) (configured : rows.length = (width g.2.1).val)
    (budget : 2 * faults (fun i => output (attempt i) pre body (Array.to_slice a)) 0 rows < rows.length) :
    EnvelopeRead g.2.1 rows f pre body := by
  let writes := fun i => output (attempt i) pre body (Array.to_slice a)
  have done : ∀ i, i < rows.length → Staged f pre body (writes i) := by
    intro i hi
    have success := (sequenceStore seq).2.1 i (by omega)
    obtain ⟨rest,exec,flags⟩ := completedSpec (attempt i) pre body (Array.to_slice a)
    obtain ⟨create,sync⟩ := flags success
    rw [create,sync,success] at exec
    exact ⟨a,(attempt i).events,rest,enc,exec⟩
  change 2 * faults writes 0 rows < rows.length at budget
  obtain ⟨j,_,hi,len,sz⟩ := survivorLength writes rows 0 (by omega)
  have length : len.val = (wire f (raw pre.val) (raw body.val)).length := by
    rw [← stagedWire (done j (by omega)),raw,List.length_map,sz]
  have published := damagedRows f pre body writes len length rows 0 (fun i _ h => done i (by omega))
  exact ⟨len,publishedVote live g mem f pre body named len rows _ published configured budget⟩

def manifestRows (fs : Inodes) (base : Nat) (five : Bool) (fault : Nat → ReplicaSize.Row) :=
  (List.range (width five).val).map (observedRows fs (fun i => base+i) fault)

theorem prefixVote {pre body a attempt base start five phase disk f}
    (kind : UnitKind) (named : raw pre.val = ReplicaName.name (firstGen five kind))
    (enc : replica.seal_trailer pairAdapter f pre body = ok a)
    (run : FirstPrefix pre body (Array.to_slice a) attempt base start five phase disk)
    (pending : Bool) (tails : List String) {es : List RawEntry}
    (order : es.Perm (baseline ((firstNamespace (firstGen five kind) disk pending phase).map Prod.fst) tails))
    (fs : Inodes) (fault : Nat → ReplicaSize.Row)
    (fits : (wire f (raw pre.val) (raw body.val)).length ≤ Usize.max)
    (stable : prefixVisible pending phase = true → fs.stored = asItems disk)
    (budget : prefixVisible pending phase = true → 2 * fs.bad.length < (width five).val) :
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
  have stored : ∀ i, i < (width five).val →
      (fs.stored (base+i)).map (fun v => v.val) = some (writes i) := by
    intro i hi
    have success := (sequenceStore seq).2.1 i hi
    obtain ⟨rest,exec,flags⟩ := completedSpec (attempt i) pre body (Array.to_slice a)
    obtain ⟨create,sync⟩ := flags success
    rw [create,sync,success] at exec
    have stage : Staged f pre body (writes i) := ⟨a,(attempt i).events,rest,enc,exec⟩
    have bound : (writes i).length ≤ Usize.max := by
      rw [← stagedWire stage,raw,List.length_map] at fits
      exact fits
    rw [stable seen,(sequenceStore seq).1,putLookup _ _ _ hi,byteItem,dite_eq_left bound]
    rw [Option.map_some,alloc.vec.Vec.from_val]
  let media := mediaOfRows (fun _ => none) five writes fs (fun i => base+i) fault
    (fun _ _ _ _ => Nat.add_left_cancel) (budget seen) stored
  have live := (cacheInvariant (firstCache five kind)).1
  refine sequenceVote live (firstGen five kind) (by simp) named enc seq _ (by simp [manifestRows,firstGen]) ?_
  rw [show (manifestRows fs base five fault).length = (width five).val by simp [manifestRows]]
  exact mediaBudget media

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
