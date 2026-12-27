import ReplicaFloor
namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage

theorem capacitySpec (h b limit : Std.Usize) :
    replica.fits_envelope h b limit = ok (decide (h.val + b.val + 4 ≤ limit.val)) := by
  have bounded : limit.val ≤ Usize.max := by scalar_tac
  have first := Usize.checked_add_bv_spec h b
  cases eq : Usize.checked_add h b with
  | none =>
    rw [eq] at first
    have overflow : Usize.max < h.val + b.val := first
    have no : ¬ h.val + b.val + 4 ≤ limit.val := by omega
    simp [replica.fits_envelope,lift,eq,no]
  | some content =>
    rw [eq] at first
    have size : content.val = h.val + b.val := first.2.1
    have second := Usize.checked_add_bv_spec content 4#usize
    cases endEq : Usize.checked_add content 4#usize with
    | none =>
      rw [endEq] at second
      have overflow : Usize.max < content.val + 4 := second
      have no : ¬ h.val + b.val + 4 ≤ limit.val := by omega
      simp [replica.fits_envelope,lift,eq,endEq,no]
    | some total =>
      rw [endEq] at second
      have totalSize : total.val = content.val + 4 := second.2.1
      simp [replica.fits_envelope,lift,eq,endEq,totalSize,size]

theorem rejectedCapacity (h b limit : Std.Usize) (large : limit.val < h.val+b.val+4) :
    replica.fits_envelope h b limit = ok false := by
  rw [capacitySpec,decide_eq_false (not_le.mpr large)]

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
noncomputable def checkedStage (header body limit : Std.Usize)
    (other : replica.Barrier → Bool) : replica.Barrier → Bool
  | .Stage => other .Stage && decide (replica.fits_envelope header body limit = ok true)
  | op => other op

theorem capacityGate {header body limit : Std.Usize} {five result}
    (other : replica.Barrier → Bool) (good : Nat → Bool)
    (run : replica.publish (barriers (checkedStage header body limit other) good)
      () five = ok (result,()))
    (accepted : result ≠ .Rejected) :
    header.val + body.val + 4 ≤ limit.val := by
  by_contra failed
  have miss := rejectedCapacity header body limit (Nat.lt_of_not_le failed)
  simp [replica.publish,barriers,checkedStage,miss] at run
  exact accepted run.symm

theorem acceptedCapacity {five result} (f : PairDigest) (pre body : Buffer)
    (limit : Size) (other : replica.Barrier → Bool) (good : Nat → Bool)
    (run : replica.publish (barriers (checkedStage pre.len body.len limit other) good)
      () five = ok (result,()))
    (accepted : result ≠ .Rejected) :
    (wire f (raw pre.val) (raw body.val)).length ≤ limit.val := by
  have fit := capacityGate other good run accepted
  simp only [wire,raw,digestBytes,List.length_append,List.length_map,List.length_range]
  exact fit

theorem checkedEvidence (tree : Folders) (target : Gen) (folder : Folder)
    (inner : Payload → Option Manifest)
    (decode : Data → Option Replication.Bundle) (expected : Replication.Bundle)
    (diff : Bool) (s : ChainImage) (os : List Word) (d : Storage)
      (kind : target.2.2 = if diff then .diff else .log)
      (writer : Writer diff target.1 s os)
      (lookup : tree target = some folder) (policy : d.five = target.2.1)
      (codec : decode (raw s.current.val) = some expected)
      (f : PairDigest) (pre body : Buffer) (attempt : Nat → Attempt)
      (other : replica.Barrier → Bool) (result : replica.Outcome)
      (named : raw pre.val = name target)
      (accepted : result ≠ .Rejected)
      (checked : inner (raw body.val) = some (fullPlan d.crc s os))
      (limit : Size) (readerLimit : limit.val = vecLimit)
      {live : Nat → Prop} (b : Blocks live d.five) (prior : PriorImage)
      (old : List Word) (xs : List DiskEdit) (initial : Nat → Item) (final : Staging)
      (items : xs.map toEdit = entries s) (orig : originsAt target.1 prior old 0 xs = os)
      (steps : PartSteps b.toPartPaths d target.1 prior old 0 xs (beginStage initial) final)
      (names : final.names = folder.parts)
      (loads : InitialReads (d := d) b initial target.1 prior old 0 xs)
      (fs : Inodes)
      (observed : ∀ j, j < xs.length →
        (d.observed j).val = publicSlots d fs b (folderParts tree) target j)
      (budget : 2 * fs.bad.length < (width d.five).val)
      (reads : let base := b.floor + 5*xs.length
        ∀ i, i < (width d.five).val → base+i ∉ fs.bad →
        ∃ (n : Word) (file bytes : alloc.vec.Vec Std.U8),
          fs.observed (base+i) = some file ∧ (folder.manifest i).1 = some n ∧
          n.val = file.val.length ∧ ReadChunks (n.val+1) file.val bytes.val ∧
          (folder.manifest i).2 = some bytes)
      (writes : ∀ a, replica.seal_trailer pairAdapter f pre body = ok a →
        let trailer := Array.to_slice a
        replica.publish (barriers (checkedStage pre.len body.len limit other) (fun i => completed (attempt i) pre body trailer))
          () d.five = ok (result,()) ∧
        fs.stored = putSlots final.bytes (b.floor + 5*xs.length)
          (fun i => output (attempt i) pre body trailer) (width d.five).val) :
    (wire f (raw pre.val) (raw body.val)).length ≤ vecLimit ∧
    FolderEvidence tree target folder inner decode expected := by
  obtain ⟨a,tr,_⟩ := trailerSpec (f (raw pre.val) (raw body.val))
  have enc : replica.seal_trailer pairAdapter f pre body = ok a := by
    simp only [replica.seal_trailer,pairAdapter,bind_ok,tr]
  have fit := acceptedCapacity f pre body limit other _ (writes a enc).1 accepted
  rw [readerLimit] at fit
  exact ⟨fit,stagedEvidence tree target folder inner decode expected diff s os d kind writer
    lookup policy codec f pre body attempt (checkedStage pre.len body.len limit other) result
    named accepted checked (fit.trans (Nat.div_le_self _ _)) b prior old xs initial final
    items orig steps names loads fs observed budget reads writes⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
