import ReplicaAnyFailure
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

def syncScript (x y z : Nat → Chunks) (j i : Nat) : Attempt :=
  { splitAttempt (x i) (y i) (z i) with sync := decide (i ≠ j) }

theorem syncStopped {pre body trailer : Buffer} {x y z : Chunks}
    (hx : Covers x pre) (hy : Covers y body) (hz : Covers z trailer) :
    StopsAt pre body trailer { splitAttempt x y z with sync := false }
      (pre.val ++ body.val ++ trailer.val) := by
  obtain ⟨rest,run,_⟩ := completedSpec { splitAttempt x y z with sync := false } pre body trailer
  have first := chunkTransfer hx (chunkScript y ++ chunkScript z) []
  have second := chunkTransfer hy (chunkScript z) pre.val
  have third := chunkTransfer hz [] (pre.val ++ body.val)
  rw [List.nil_append] at first
  rw [List.append_nil] at third
  simp [splitAttempt,replica.stage_slot,slot,replica.write_slot,writing.complete,
    first,second,third] at run
  exact ⟨rfl,run.1,by simpa [splitAttempt] using run.2.2.symm⟩

theorem successfulBytes {a : Attempt} {pre body trailer : Buffer}
    (done : completed a pre body trailer = true) :
    output a pre body trailer = pre.val ++ body.val ++ trailer.val := by
  let h := slotSpec a.create a.sync a.events pre body trailer
  have post := h.choose_spec.choose_spec.choose_spec.2
  change h.choose = true at done
  rw [ite_eq_left done] at post
  exact post.2.2

theorem priorBytes {pre body trailer attempt base start j d}
    (seq : DiskSequence pre body trailer attempt base start j d) :
    ∀ i, i < j → d (base+i) = some (pre.val ++ body.val ++ trailer.val) := by
  induction seq with
  | empty => simp
  | @write n before after prior step ih =>
    have done := actionSuccess step
    obtain ⟨_,_,flags⟩ := completedSpec (attempt n) pre body trailer
    rw [runAction] at step
    split at step
    · rw [Result.ok.injEq,Prod.mk.injEq] at step
      rw [← step.2,nextDisk,ite_eq_left (flags done).1,successfulBytes done]
      intro i hi
      by_cases last : i = n
      · simp [last]
      · rw [Function.update_of_ne (by omega)]
        exact ih i (by omega)
    · simp at step

theorem syncFailureRestart {pre body trailer : Buffer} (x y z : Nat → Chunks)
    (base : Nat) {j : Nat} {five : Bool} (index : j < (width five).val)
    (cover : ∀ i, i ≤ j → Covers (x i) pre ∧ Covers (y i) body ∧ Covers (z i) trailer)
    (kind : UnitKind) :
    ∃ disk, replica.publish (diskPublisher pre body trailer (syncScript x y z j) base
        (bootBarriers true)) freshStage five = ok (.Rejected,disk) ∧
      (∀ k, disk k = if base ≤ k ∧ k ≤ base+j then some (pre.val ++ body.val ++ trailer.val)
        else none) ∧
      ∃ saved, ∀ (ops : List LaterEdit) (binding : Option Nat → Option Nat),
        (∀ k, binding k ∈ jointHistory (saved,[none]) ops k) →
        ∀ (tails : List String) (es : List RawEntry),
          es.Perm (firstListing five kind (decide (binding none = some 0)) tails) →
          BootAbsent es := by
  obtain ⟨hx,hy,hz⟩ := cover j le_rfl
  have stop : StopsAt pre body trailer (syncScript x y z j j)
      (pre.val ++ body.val ++ trailer.val) := by
    simpa [syncScript] using syncStopped hx hy hz
  have earlier : ∀ i, i < j → completed (syncScript x y z j i) pre body trailer = true := by
    intro i hi
    obtain ⟨u,v,w⟩ := cover i hi.le
    simpa [syncScript,hi.ne,splitAttempt] using splitCompleted u v w
  obtain ⟨d,seq,run⟩ := stoppedRun (base := base) _ index earlier stop
  refine ⟨_,run,?_,rejectedBoot run freshLife 0 kind⟩
  intro k
  by_cases last : k = base+j
  · simp [last]
  rw [Function.update_of_ne last]
  split
  · have eq := priorBytes seq (k-base) (by omega)
    rwa [Nat.add_sub_of_le (by omega : base ≤ k)] at eq
  · exact sequenceOutside seq k (by omega)

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
