import ReplicaBootEvents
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

-- Each positive write has its own finite number of preceding interruptions.
abbrev Chunks := List (Nat × Std.Usize)
def chunkScript : Chunks → ByteWrite.Events
  | [] => []
  | (retries,n)::xs => List.replicate retries .Interrupted ++ .Written n :: chunkScript xs

def Covers (xs : Chunks) (b : Buffer) :=
  (∀ x ∈ xs, 0 < x.2.val) ∧ (xs.map (fun x => x.2.val)).sum = b.length

theorem retryTransfer {b : Buffer} {es} (h : b.length ≠ 0)
    (done : Transfers b es) (n : Nat) :
    Transfers b (List.replicate n .Interrupted ++ es) := by
  induction n with
  | zero => exact done
  | succ n ih =>
    intro rest prior
    unfold writing.complete_loop
    rw [loop]
    simpa [List.replicate_succ,writing.complete_loop,writing.complete_loop.body,
      core.slice.Slice.is_empty,h,ByteWrite.device] using ih rest prior

theorem chunkTransfer {xs : Chunks} {b : Buffer} (cover : Covers xs b) :
    Transfers b (chunkScript xs) := by
  induction xs generalizing b with
  | nil => exact emptyTransfer b (by simpa using cover.2.symm)
  | cons x xs ih =>
    obtain ⟨r,n⟩ := x
    have pos : 0 < n.val := cover.1 (r,n) (by simp)
    have sum := cover.2
    simp only [List.map_cons,List.sum_cons] at sum
    rw [chunkScript]
    apply retryTransfer (by omega)
    apply progressTransfer (by scalar_tac) (by omega)
    apply ih
    refine ⟨fun x hx => cover.1 x (by simp [hx]),?_⟩
    change _ = (b.drop n).val.length
    rw [Slice.getElem!_val_drop,List.length_drop]
    have same : b.val.length = b.length := rfl
    omega

def byteChunks (interrupts : Nat) (b : Buffer) : Chunks :=
  List.replicate b.length (interrupts,1#usize)

theorem byteCoverage (interrupts : Nat) (b : Buffer) : Covers (byteChunks interrupts b) b := by
  constructor
  · intro x mem
    have eq := (List.mem_replicate.mp mem).2
    subst x
    simp
  · simp [byteChunks]

def splitAttempt (x y z : Chunks) : Attempt :=
  ⟨true,true,chunkScript x ++ (chunkScript y ++ chunkScript z)⟩

theorem splitCompleted {pre body trailer : Buffer} {x y z : Chunks}
    (hx : Covers x pre) (hy : Covers y body) (hz : Covers z trailer) :
    completed (splitAttempt x y z) pre body trailer = true := by
  obtain ⟨rest,run,_⟩ := completedSpec (splitAttempt x y z) pre body trailer
  have first := chunkTransfer hx (chunkScript y ++ chunkScript z) []
  have second := chunkTransfer hy (chunkScript z) pre.val
  have third := chunkTransfer hz [] (pre.val ++ body.val)
  rw [List.nil_append] at first
  rw [List.append_nil] at third
  simp [splitAttempt,replica.stage_slot,slot,replica.write_slot,writing.complete,
    first,second,third] at run
  exact run.1
theorem partitionRecovery {pre body f a} (x y z : Nat → Chunks)
    (base : Nat) (five synced : Bool) (limit : Std.Usize)
    (kind : UnitKind) (named : raw pre.val = ReplicaName.name (firstGen five kind))
    (enc : replica.seal_trailer pairAdapter f pre body = ok a)
    (fit : replica.fits_envelope pre.len body.len limit = ok true)
    (success : ∀ i, i < (width five).val → Covers (x i) pre ∧ Covers (y i) body ∧ Covers (z i) (Array.to_slice a))
    (junk : Nat → Item) (fault : Nat → ReplicaSize.Row) (tails : List String) :
    ∃ disk, replica.publish (diskPublisher pre body (Array.to_slice a) (fun i => splitAttempt (x i) (y i) (z i)) base
      (checkedStage pre.len body.len limit (bootBarriers synced))) freshStage five =
      ok (bootResult synced,disk) ∧
      EnvelopeRead five (bootRows disk base five junk fault) f pre body ∧
      (synced = false → ∀ n,
        let event := fun names => BootEvent.mk .Uncertain names (firstGen five kind)
          (EnvelopeRead five (bootRows disk base five junk fault) f pre body)
        RescannedChain (List.replicate n (event (baseline [] tails)))
          (event (baseline [firstGen five kind] tails))) := by
  refine scriptedRecovery (fun i => splitAttempt (x i) (y i) (z i)) base five synced limit
    kind named enc fit ?_ junk fault tails
  intro i hi
  obtain ⟨hx,hy,hz⟩ := success i hi
  exact splitCompleted hx hy hz

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
