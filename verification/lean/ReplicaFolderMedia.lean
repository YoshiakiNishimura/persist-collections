import ReplicaFolder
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

theorem chunksLength {n xs ys} (h : ReadChunks n xs ys) :
    ys.length = min n xs.length := by
  induction h with
  | eof => simp
  | limit => simp
  | read chunk _ _ ih =>
    simp only [List.length_append]
    omega

structure ManifestMedia (folder : Folder) (five : Bool) (out : Nat → ByteWrite.Bytes) where
  fs : Inodes
  inode : Nat → Nat
  distinct : UniqueSlots (width five).val inode
  budget : 2 * fs.bad.length < (width five).val
  written : ∀ i, i < (width five).val →
    (fs.stored (inode i)).map (fun v => v.val) = some (out i)
  reads : ∀ i, i < (width five).val → inode i ∉ fs.bad →
    ∃ (n : Word) (file bytes : alloc.vec.Vec Std.U8),
      fs.observed (inode i) = some file ∧ (folder.manifest i).1 = some n ∧
      n.val = file.val.length ∧ ReadChunks (n.val+1) file.val bytes.val ∧
      (folder.manifest i).2 = some bytes

variable {folder : Folder} {five : Bool} {out : Nat → ByteWrite.Bytes}

theorem intactMedia (m : ManifestMedia folder five out) {i} (hi : i < (width five).val)
    (good : m.inode i ∉ m.fs.bad) : intact (out i) (folder.manifest i) := by
  obtain ⟨n,file,bytes,seen,metadata,sz,read,payload⟩ := m.reads i hi good
  rw [m.fs.stable _ good] at seen
  have write := m.written i hi
  rw [seen,Option.map_some,Option.some.injEq] at write
  have len := chunksLength read
  have eq := belowLimit read (by omega)
  exact ⟨bytes,payload,eq.trans write,n,metadata,by rw [sz,write]⟩

theorem mediaCount (m : ManifestMedia folder five out) (i n : Nat)
    (bound : i+n ≤ (width five).val) :
    faults out i ((List.range' i n).map folder.manifest) ≤
      (((List.range' i n).map m.inode).map m.fs.mark).count true := by
  induction n generalizing i with
  | zero => simp [faults]
  | succ n ih =>
    have next := ih (i+1) (by omega)
    rw [List.range'_succ,List.map_cons,List.map_cons,List.map_cons,faults,List.count_cons]
    by_cases bad : m.inode i ∈ m.fs.bad
    · simp only [Inodes.mark,decide_eq_true bad] at *
      split <;> simp at next ⊢ <;> omega
    · rw [ite_eq_left (intactMedia m (by omega) bad)]
      omega

theorem mediaBudget (m : ManifestMedia folder five out) :
    2 * faults out 0 (folder.rows five) < (width five).val := by
  have count := mediaCount m 0 (width five).val (by omega)
  rw [← List.range_eq_range'] at count
  have nd : ((List.range (width five).val).map m.inode).Nodup :=
    List.Nodup.map_on (fun i hi j hj =>
      m.distinct i j (List.mem_range.mp hi) (List.mem_range.mp hj)) List.nodup_range
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (count.trans (inodeBound m.fs _ nd))) m.budget

theorem folderFromMedia (tree : Folders) (target : Gen) (folder : Folder)
    (inner : Payload → Option Manifest)
    (decode : Data → Option Replication.Bundle) (expected : Replication.Bundle)
    (diff : Bool) (s : ChainImage) (os : List Word) (d : Storage)
      (kind : target.2.2 = if diff then .diff else .log)
      (writer : Writer diff target.1 s os)
      (trace : DirectoryTrace d target (folderParts tree) folder.parts s os) (policy : d.five = target.2.1)
      (codec : decode (raw s.current.val) = some expected)
      (f : PairDigest) (pre body : Buffer) (attempt : Nat → Attempt)
      (other : replica.Barrier → Bool) (result : replica.Outcome)
      (named : raw pre.val = name target)
      (accepted : result ≠ .Rejected)
      (checked : inner (raw body.val) = some (fullPlan d.crc s os))
      (writes : ∀ a, replica.seal_trailer pairAdapter f pre body = ok a →
        let trailer := Array.to_slice a
        replica.publish (barriers other (fun i => completed (attempt i) pre body trailer))
          () d.five = ok (result,()) ∧
        Nonempty (ManifestMedia folder d.five (fun i => output (attempt i) pre body trailer))) :
    FolderEvidence tree target folder inner decode expected := by
  refine .recorded diff s os d kind writer trace policy codec f pre body attempt other
    result named accepted checked ?_
  intro a enc
  obtain ⟨run,⟨media⟩⟩ := writes a enc
  exact ⟨run,mediaBudget media⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
