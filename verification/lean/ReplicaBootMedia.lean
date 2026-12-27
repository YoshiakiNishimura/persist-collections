import ReplicaPrivateRetry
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

def damagedStage (d : DiskBytes) (bad : List Nat) (junk : Nat → Item) : Inodes where
  bad := bad
  stored := asItems d
  observed := fun k => if k ∈ bad then junk k else asItems d k
  stable := by intro k h; simp [h]

def maximumDamage (base : Nat) (five : Bool) :=
  if five then [base,base+1] else [base]

theorem stageDamageCount (d : DiskBytes) (base : Nat) (five : Bool) (junk : Nat → Item) :
    2 * localFaults (damagedStage d (maximumDamage base five) junk) base five + 1 =
      (width five).val := by
  cases five
  · change 2 * (([0,1,2] : List Nat).map _).count true + 1 = 3
    simp [Inodes.mark,damagedStage,maximumDamage]
  · change 2 * (([0,1,2,3,4] : List Nat).map _).count true + 1 = 5
    simp [Inodes.mark,damagedStage,maximumDamage]

theorem checkedStageBytes {pre body attempt base other start five r disk limit f a}
    (enc : replica.seal_trailer pairAdapter f pre body = ok a)
    (run : replica.publish (diskPublisher pre body (Array.to_slice a) attempt base
      (checkedStage pre.len body.len limit other)) start five = ok (r,disk))
    (accepted : r ≠ .Rejected) {i} (hi : i < (width five).val) :
    (asItems disk (base+i)).map (fun v => v.val) = disk (base+i) := by
  obtain ⟨seq,pub⟩ := publishSequence run accepted
  have fit := acceptedCapacity f pre body limit other _ pub accepted
  have bound : limit.val ≤ Usize.max := by scalar_tac
  obtain ⟨bytes,eq,wireEq⟩ := Option.map_eq_some_iff.mp (sequenceWire enc seq i hi)
  have small : bytes.length ≤ Usize.max := by
    rw [← wireEq,raw,List.length_map] at fit
    exact fit.trans bound
  simp [asItems,eq,byteItem,small,alloc.vec.Vec.from_val]


def bootRows (disk : DiskBytes) (base : Nat) (five : Bool)
    (junk : Nat → Item) (fault : Nat → ReplicaSize.Row) :=
  manifestRows (damagedStage disk (maximumDamage base five) junk) base five fault

theorem damagedEpoch {pre body a attempt base five disk f other r limit}
    (kind : UnitKind) (named : raw pre.val = ReplicaName.name (firstGen five kind))
    (enc : replica.seal_trailer pairAdapter f pre body = ok a)
    (run : replica.publish (diskPublisher pre body (Array.to_slice a) attempt base
      (checkedStage pre.len body.len limit other)) freshStage five = ok (r,disk))
    (accepted : r ≠ .Rejected)
    {new} (binding : Option Nat → Option Nat) (tails : List String) {es : List RawEntry}
    (order : es.Perm (baseline ((firstNamespace (firstGen five kind) disk
      (decide (binding none = some new)) (acceptedPhase r)).map Prod.fst) tails))
    (ops : List LaterEdit) (away : ∀ op ∈ ops, awayFromStage base (width five).val op)
    (crash : ∀ k, binding k ∈ jointHistory (acceptedHistory freshLife new r) ops k)
    (junk : Nat → Item) (fault : Nat → ReplicaSize.Row) :
    BootEpoch ⟨r,es,firstGen five kind,EnvelopeRead five (bootRows disk base five junk fault) f pre body⟩ := by
  refine .accepted kind named enc run accepted binding tails order
    (damagedStage disk (maximumDamage base five) junk) fault ops away crash ?_ ?_
  · intro _ i hi _
    have trace := laterTrace (t := freshLife) .synced ops away
    have eq := reopenedSlots trace (binding := fun k => binding (some k))
      (fun k => crash (some k)) (freshObjects disk) hi
    exact (checkedStageBytes enc run accepted hi).trans eq.symm
  · intro _
    have count := stageDamageCount disk base five junk
    omega

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
