import ReplicaManifestRows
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
theorem diskRows (tree : Folders) (target : Gen) (children : Children)
    (inner : Payload → Option Manifest)
    (decode : Data → Option Replication.Bundle) (expected : Replication.Bundle)
    (diff : Bool) (s : ChainImage) (os : List Word) (d : Storage)
      (kind : target.2.2 = if diff then .diff else .log)
      (writer : Writer diff target.1 s os)
      (policy : d.five = target.2.1)
      (codec : decode (raw s.current.val) = some expected)
      (f : PairDigest) (pre body : Buffer) (attempt : Nat → Attempt)
      (other : replica.Barrier → Bool) (result : replica.Outcome)
      (named : raw pre.val = ReplicaName.name target)
      (accepted : result ≠ .Rejected)
      (checked : inner (raw body.val) = some (fullPlan d.crc s os))
      (limit : Size) (readerLimit : limit.val = vecLimit)
      {live : Nat → Prop} (b : Blocks live d.five) (prior : PriorImage)
      (old : List Word) (xs : List DiskEdit) (initial : Nat → Item) (final : Staging)
      (items : xs.map toEdit = entries s) (orig : originsAt target.1 prior old 0 xs = os)
      (steps : PartSteps b.toPartPaths d target.1 prior old 0 xs (beginStage initial) final)
      (names : final.names = children)
      (loads : InitialReads (d := d) b initial target.1 prior old 0 xs)
      (fs : Inodes)
      (observed : ∀ j, j < xs.length →
        (d.observed j).val = publicSlots d fs b (folderParts tree) target j)
      (budget : 2 * fs.bad.length < (width d.five).val)
      (fault : Nat → ReplicaSize.Row)
      (lookup : tree target = some ⟨children,observedRows fs (fun i => b.floor + 5*xs.length + i) fault⟩)
      (start finish : DiskBytes) (initialFiles : asItems start = final.bytes)
      (observations : fs.stored = asItems finish)
      (writes : ∀ a, replica.seal_trailer pairAdapter f pre body = ok a →
        replica.publish (diskPublisher pre body (Array.to_slice a) attempt
          (b.floor + 5*xs.length) (checkedStage pre.len body.len limit other))
          start d.five = ok (result,finish)) :
    (wire f (raw pre.val) (raw body.val)).length ≤ vecLimit ∧
    FolderEvidence tree target ⟨children,observedRows fs (fun i => b.floor + 5*xs.length + i) fault⟩ inner decode expected := by

  refine diskEvidence tree target _ inner decode expected diff s os d kind writer lookup policy
    codec f pre body attempt other result named accepted checked limit readerLimit b prior old xs
    initial final items orig steps names loads fs observed budget ?_ start finish initialFiles observations writes
  obtain ⟨a,tr,_⟩ := trailerSpec (f (raw pre.val) (raw body.val))
  have enc : replica.seal_trailer pairAdapter f pre body = ok a := by
    simp only [replica.seal_trailer,pairAdapter,bind_ok,tr]
  obtain ⟨seq,pub⟩ := publishSequence (writes a enc) accepted
  have fits := acceptedCapacity f pre body limit other _ pub accepted
  rw [readerLimit] at fits
  let base := b.floor + 5*xs.length
  obtain ⟨_,complete⟩ := acceptedStore enc pub accepted (fits.trans (Nat.div_le_self _ _))
    (asItems start) base
  let media := mediaOfRows children d.five
    (fun i => output (attempt i) pre body (Array.to_slice a)) fs (fun i => base+i) fault
    (fun _ _ _ _ => Nat.add_left_cancel) budget (by
      intro i hi
      rw [observations,(sequenceStore seq).1]
      exact (complete i hi).1)
  exact media.reads

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
