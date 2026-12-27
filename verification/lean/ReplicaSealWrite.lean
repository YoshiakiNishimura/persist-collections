import ReplicaSeal

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage
open ByteWrite (Events)
open ReplicaAdapter ReplicaPipeline
open Adaptive.TypedGraph Adaptive.TypedGraph.AdaptiveReplication
open PersistCollections RepeatedRecoveryCTL RecoveryCTL.Mode
open MigrationCTL (engine)
open Replication (chosen)
noncomputable section

/-- The writer supplies two updates to the checksum implementation.
    The only checksum law required here is equality with hashing their
    concatenation, for these particular buffers. -/
theorem sealedCut (five : Bool) (i : Nat) (inRange : i < if five then 5 else 3)
    (create sync : Bool) (es : Events) (pre body : Buffer)
    (f : Digest) (streamed : Std.U32)
    (updates : streamed = f (raw pre.val ++ raw body.val))
    {c q w last} (h : History c q (w,MigrationCTL.Phase.pinned,running) last) (kept : Bool) :
    ∃ a done rest out, replica.trailer streamed = ok a ∧
      replica.stage_slot (slot create sync) (es,[]) pre body (Array.to_slice a) =
        ok (done,rest,out) ∧
      (if done then create = true ∧ sync = true ∧
         raw out = sealedBytes f (raw pre.val) (raw body.val) ∧
         ∀ bytes : Buffer, bytes.val = out →
           replica.open_envelope adapter bytes pre f = ok (some body)
       else (∃ tail, raw out ++ tail = sealedBytes f (raw pre.val) (raw body.val)) ∧
         replica.publish ReplicaAdapter.device (i+1,[]) five =
           ok (.Rejected,0,(before five).take (i+2)) ∧
         let cut := phase w five (i+1)
         chosen cut kept = .source ∧ ∃ bound, History c q (w,cut,running) bound ∧
           Above (MigrationCTL.version w .source) bound ∧
           AG engine (w,cut,recovered .source) (guarantee engine bound)) := by
  obtain ⟨a,tr,encoded⟩ := trailerSpec streamed
  have wire : raw (pre.val ++ body.val ++ (Array.to_slice a).val) =
      sealedBytes f (raw pre.val) (raw body.val) := by
    rw [sealedBytes,← updates,← encoded]
    simp [raw]
  obtain ⟨done,rest,out,run,post⟩ := privateCut five i inRange create sync es pre body
    (Array.to_slice a) h kept
  refine ⟨a,done,rest,out,tr,run,?_⟩
  cases done
  · change (∃ tail, out ++ tail = _) ∧ _ at post
    obtain ⟨⟨tail,eq⟩,safe⟩ := post
    refine ⟨⟨raw tail,?_⟩,safe⟩
    rw [← wire,← eq]
    simp [raw]
  · change create = true ∧ sync = true ∧ out = _ at post
    obtain ⟨created,synced,rfl⟩ := post
    refine ⟨created,synced,wire,?_⟩
    intro bytes eq
    rw [openIff,eq]
    exact wire

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
