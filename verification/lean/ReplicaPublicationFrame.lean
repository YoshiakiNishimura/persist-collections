import ReplicaReopenCut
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

def PreservesOccupied (d e : DiskBytes) := ∀ k, d k ≠ none → e k = d k

theorem slotFrame {pre body trailer a k d done e}
    (step : slotAction pre body trailer a k d = ok (done,e)) :
    PreservesOccupied d e := by
  intro j used
  rw [runAction] at step
  split at step
  next free =>
    have diff : j ≠ k := by rintro rfl; contradiction
    rw [Result.ok.injEq,Prod.mk.injEq] at step
    rw [← step.2,nextDisk]
    split <;> simp [diff]
  next =>
    rw [Result.ok.injEq,Prod.mk.injEq] at step
    rw [← step.2]

theorem PreservesOccupied.thenSlot {start d e pre body trailer a k done}
    (prior : PreservesOccupied start d)
    (step : slotAction pre body trailer a k d = ok (done,e)) :
    PreservesOccupied start e := by
  intro j used
  have eq := prior j used
  exact (slotFrame step j (eq.symm ▸ used)).trans eq

theorem publicationFrame {pre body trailer attempt base other start five result final}
    (run : replica.publish (diskPublisher pre body trailer attempt base other) start five =
      ok (result,final)) :
    PreservesOccupied start final := by
  obtain ⟨b0,s0,e0⟩ := totalAction pre body trailer (attempt 0) (base+0) start
  obtain ⟨b1,s1,e1⟩ := totalAction pre body trailer (attempt 1) (base+1) s0
  obtain ⟨b2,s2,e2⟩ := totalAction pre body trailer (attempt 2) (base+2) s1
  obtain ⟨b3,s3,e3⟩ := totalAction pre body trailer (attempt 3) (base+3) s2
  obtain ⟨b4,s4,e4⟩ := totalAction pre body trailer (attempt 4) (base+4) s3
  rw [Nat.add_zero] at e0
  have initial : PreservesOccupied start start := fun _ _ => rfl
  have a0 := initial.thenSlot e0
  have a1 := a0.thenSlot e1
  have a2 := a1.thenSlot e2
  have a3 := a2.thenSlot e3
  have a4 := a3.thenSlot e4
  cases five <;> simp [replica.publish,diskPublisher,e0,e1,e2,e3,e4] at run
  all_goals split_ifs at run <;> simp at run <;> rw [← run.2] <;> assumption

theorem preserveOlderVote {pre body trailer attempt base other start five result final}
    (run : replica.publish (diskPublisher pre body trailer attempt base other) start five =
      ok (result,final))
    {oldPre oldBody oldTrailer oldAttempt oldBase before wide}
    (older : DiskSequence oldPre oldBody oldTrailer oldAttempt oldBase before (width wide).val start)
    {junk fault f}
    (vote : EnvelopeRead wide (bootRows start oldBase wide junk fault) f oldPre oldBody) :
    EnvelopeRead wide (bootRows final oldBase wide junk fault) f oldPre oldBody := by
  have same : ∀ i, i < (width wide).val → final (oldBase+i) = start (oldBase+i) := by
    intro i hi
    exact publicationFrame run _ (by rw [priorBytes older i hi]; simp)
  rwa [bootRowsLocal same]

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
