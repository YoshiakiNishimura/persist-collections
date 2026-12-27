import ReplicaFreshStageRun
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

-- Each old object may disappear, survive, or contain arbitrary crash bytes.
def residualStage (d : DiskBytes) (damage : Nat → ByteWrite.Bytes → Option ByteWrite.Bytes) :
    DiskBytes := fun k => (d k).bind (damage k)

theorem retainedRetry {old payload trailer : Buffer} (x y z : Nat → Chunks)
    (base : Nat) {j : Nat} {wide : Bool} (index : j < (width wide).val)
    (cover : ∀ i, i ≤ j → Covers (x i) old ∧ Covers (y i) payload ∧ Covers (z i) trailer)
    (damage : Nat → ByteWrite.Bytes → Option ByteWrite.Bytes)
    {pre body f a} (five : Bool) (limit : Std.Usize)
    (kind : UnitKind) (named : raw pre.val = ReplicaName.name (firstGen five kind))
    (enc : replica.seal_trailer pairAdapter f pre body = ok a)
    (fit : replica.fits_envelope pre.len body.len limit = ok true)
    (junk : Nat → Item) (fault : Nat → ReplicaSize.Row)
    (tails : List String) {es : List RawEntry} (listing : es.Perm (baseline [] tails))
    {after : List RawEntry} (scan : after.Perm (baseline [firstGen five kind] tails)) :
    let fresh := base + (width wide).val
    ∃ failed disk, replica.publish (diskPublisher old payload trailer (syncScript x y z j) base
        (bootBarriers true)) freshStage wide = ok (.Rejected,failed) ∧
      createPermitted es = ok true ∧
      replica.publish (diskPublisher pre body (Array.to_slice a)
        (fun _ => transferAttempt fullEvents pre body (Array.to_slice a)) fresh
        (checkedStage pre.len body.len limit (bootBarriers true))) (residualStage failed damage) five =
        ok (.Published,disk) ∧
      (∀ k, k < fresh → disk k = residualStage failed damage k) ∧
      BootPresent after (firstGen five kind) ∧
      EnvelopeRead five (bootRows disk fresh five junk fault) f pre body := by
  obtain ⟨failed,run,image,_⟩ := syncFailureRestart x y z base index cover kind
  let fresh := base + (width wide).val
  have free : ∀ i, i < (width five).val → residualStage failed damage (fresh+i) = none := by
    intro i _
    unfold residualStage
    rw [image,ite_eq_right (by unfold fresh; omega)]
    rfl
  obtain ⟨disk,pub,frame,vote⟩ := freshStageVote fresh five limit kind named enc fit _ free junk fault
  exact ⟨failed,disk,run,firstRetry five kind false tails listing,pub,
    (fun k lt => frame k (.inl lt)),
    ⟨firstRetry five kind true tails scan,firstScan five kind true tails scan⟩,vote⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
