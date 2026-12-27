import ReplicaBootAlternatives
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

def bootBarriers (synced : Bool) : replica.Barrier → Bool
  | .SyncParent => synced
  | _ => true

def bootResult (synced : Bool) : replica.Outcome :=
  if synced then .Published else .Uncertain

theorem constructOnFree (pre body trailer : Buffer) (attempt : Nat → Attempt)
    (base n : Nat) (start : DiskBytes) (freeSlots : ∀ i, i < n → start (base+i) = none) (success : ∀ i, i < n → completed (attempt i) pre body trailer = true) :
    ∃ d, DiskSequence pre body trailer attempt base start n d := by
  induction n with
  | zero => exact ⟨_,.empty⟩
  | succ n ih =>
    obtain ⟨d,seq⟩ := ih (fun i hi => freeSlots i (by omega)) (fun i hi => success i (by omega))
    have free := (sequenceStore seq).2.2 n le_rfl
    rw [freeSlots n (by omega)] at free
    refine ⟨nextDisk pre body trailer (attempt n) (base+n) d,.write seq ?_⟩
    rw [runAction,ite_eq_left free,success n (by omega)]

theorem bootOnFree (pre body trailer : Buffer) (attempt : Nat → Attempt)
    (base : Nat) (five synced : Bool) (limit : Std.Usize) (start : DiskBytes)
    (freeSlots : ∀ i, i < (width five).val → start (base+i) = none)
    (fit : replica.fits_envelope pre.len body.len limit = ok true)
    (success : ∀ i, i < (width five).val → completed (attempt i) pre body trailer = true) :
    ∃ disk, replica.publish (diskPublisher pre body trailer attempt base
      (checkedStage pre.len body.len limit (bootBarriers synced))) start five =
      ok (bootResult synced,disk) := by
  obtain ⟨d,seq⟩ := constructOnFree pre body trailer attempt base _ start freeSlots success
  refine ⟨d,?_⟩
  cases five
  · change DiskSequence _ _ _ _ _ _ 3 _ at seq
    cases seq with | write s2 e2 =>
      cases s2 with | write s1 e1 =>
        cases s1 with | write s0 e0 =>
          cases s0
          simp only [Nat.add_zero,Nat.zero_add] at e0 e1 e2
          cases synced <;> simp [replica.publish,diskPublisher,checkedStage,fit,bootBarriers,e0,e1,e2,bootResult]
  · change DiskSequence _ _ _ _ _ _ 5 _ at seq
    cases seq with | write s4 e4 =>
      cases s4 with | write s3 e3 =>
        cases s3 with | write s2 e2 =>
          cases s2 with | write s1 e1 =>
            cases s1 with | write s0 e0 =>
              cases s0
              simp only [Nat.zero_add] at e3 e4
              simp only [Nat.add_zero,Nat.zero_add] at e0 e1 e2
              cases synced <;> simp [replica.publish,diskPublisher,checkedStage,fit,bootBarriers,e0,e1,e2,e3,e4,bootResult]

theorem constructSequence (pre body trailer : Buffer) (attempt : Nat → Attempt)
    (base n : Nat) (success : ∀ i, i < n → completed (attempt i) pre body trailer = true) :
    ∃ d, DiskSequence pre body trailer attempt base freshStage n d := by
  exact constructOnFree pre body trailer attempt base n freshStage (fun _ _ => rfl) success

theorem bootRun (pre body trailer : Buffer) (attempt : Nat → Attempt)
    (base : Nat) (five synced : Bool) (limit : Std.Usize)
    (fit : replica.fits_envelope pre.len body.len limit = ok true)
    (success : ∀ i, i < (width five).val → completed (attempt i) pre body trailer = true) :
    ∃ disk, replica.publish (diskPublisher pre body trailer attempt base
      (checkedStage pre.len body.len limit (bootBarriers synced))) freshStage five =
      ok (bootResult synced,disk) := by
  exact bootOnFree pre body trailer attempt base five synced limit freshStage (fun _ _ => rfl) fit success

theorem scriptedRecovery {pre body f a} (attempt : Nat → Attempt)
    (base : Nat) (five synced : Bool) (limit : Std.Usize)
    (kind : UnitKind) (named : raw pre.val = ReplicaName.name (firstGen five kind))
    (enc : replica.seal_trailer pairAdapter f pre body = ok a)
    (fit : replica.fits_envelope pre.len body.len limit = ok true)
    (success : ∀ i, i < (width five).val → completed (attempt i) pre body (Array.to_slice a) = true)
    (junk : Nat → Item) (fault : Nat → ReplicaSize.Row) (tails : List String) :
    ∃ disk, replica.publish (diskPublisher pre body (Array.to_slice a) attempt base
      (checkedStage pre.len body.len limit (bootBarriers synced))) freshStage five =
      ok (bootResult synced,disk) ∧
      EnvelopeRead five (bootRows disk base five junk fault) f pre body ∧
      (synced = false → ∀ n,
        let event := fun names => BootEvent.mk .Uncertain names (firstGen five kind)
          (EnvelopeRead five (bootRows disk base five junk fault) f pre body)
        RescannedChain (List.replicate n (event (baseline [] tails)))
          (event (baseline [firstGen five kind] tails))) := by
  obtain ⟨disk,run⟩ := bootRun pre body (Array.to_slice a) attempt base five synced limit fit success
  obtain ⟨⟨epoch,_,vote⟩,lost⟩ := bootAlternatives kind named enc run
    (by cases synced <;> simp [bootResult]) junk fault tails
  refine ⟨disk,run,vote,?_⟩
  intro h n
  subst synced
  exact rollbackWitness (lost rfl).1 (lost rfl).2 epoch n

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
