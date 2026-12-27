import ReplicaRetireRecovery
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

theorem vecFits (file : alloc.vec.Vec Std.U8) : file.val.length < 2^64 := by
  have h := file.property
  have bound : Usize.max < 2^64 := by
    rcases Usize.bounds_eq with e|e <;> simp [e,U32.max_eq,U64.max_eq]
  exact lt_of_le_of_lt h bound

def fileSize (file : alloc.vec.Vec Std.U8) : Word :=
  UScalar.ofNatCore file.val.length (vecFits file)

def observedRows (fs : Inodes) (inode : Nat → Nat)
    (fault : Nat → ReplicaSize.Row) (i : Nat) : ReplicaSize.Row :=
  if inode i ∈ fs.bad then fault i else
    let file := fs.observed (inode i)
    (file.map fileSize,file)

theorem exactChunks (xs : ByteWrite.Bytes) : ReadChunks (xs.length+1) xs xs := by
  cases xs with
  | nil => exact .eof
  | cons x xs => simpa using ReadChunks.read (n := 1) (x::xs) (by simp) .eof

def mediaOfRows (children : Children) (five : Bool) (out : Nat → ByteWrite.Bytes)
    (fs : Inodes) (inode : Nat → Nat) (fault : Nat → ReplicaSize.Row)
    (distinct : UniqueSlots (width five).val inode)
    (budget : 2 * fs.bad.length < (width five).val)
    (written : ∀ i, i < (width five).val →
      (fs.stored (inode i)).map (fun v => v.val) = some (out i)) :
    ManifestMedia ⟨children,observedRows fs inode fault⟩ five out where
  fs := fs
  inode := inode
  distinct := distinct
  budget := budget
  written := written
  reads := by
    intro i hi good
    obtain ⟨file,h,_⟩ := Option.map_eq_some_iff.mp (written i hi)
    have obs := (fs.stable _ good).trans h
    refine ⟨fileSize file,file,file,obs,?_,?_,?_,?_⟩
    · simp [observedRows,good,obs]
    · simp [fileSize]
    · simpa [fileSize] using exactChunks file.val
    · simp [observedRows,good,obs]

theorem observedEvidence (tree : Folders) (target : Gen) (children : Children)
    (fs : Inodes) (inode : Nat → Nat) (fault : Nat → ReplicaSize.Row)
    (inner : Payload → Option Manifest)
    (decode : Data → Option Replication.Bundle) (expected : Replication.Bundle)
    (diff : Bool) (s : ChainImage) (os : List Word) (d : Storage)
      (kind : target.2.2 = if diff then .diff else .log)
      (writer : Writer diff target.1 s os)
      (trace : DirectoryTrace d target (folderParts tree) children s os) (policy : d.five = target.2.1)
      (codec : decode (raw s.current.val) = some expected)
      (f : PairDigest) (pre body : Buffer) (attempt : Nat → Attempt)
      (other : replica.Barrier → Bool) (result : replica.Outcome)
      (named : raw pre.val = ReplicaName.name target)
      (accepted : result ≠ .Rejected)
      (checked : inner (raw body.val) = some (fullPlan d.crc s os))
      (distinct : UniqueSlots (width d.five).val inode)
      (budget : 2 * fs.bad.length < (width d.five).val)
      (writes : ∀ a, replica.seal_trailer pairAdapter f pre body = ok a →
        let trailer := Array.to_slice a
        replica.publish (barriers other (fun i => completed (attempt i) pre body trailer))
          () d.five = ok (result,()) ∧
        ∀ i, i < (width d.five).val →
          (fs.stored (inode i)).map (fun v => v.val) =
            some (output (attempt i) pre body trailer)) :
    FolderEvidence tree target ⟨children,observedRows fs inode fault⟩ inner decode expected := by
  refine folderFromMedia tree target _ inner decode expected diff s os d kind writer trace
    policy codec f pre body attempt other result named accepted checked ?_
  intro a enc
  obtain ⟨pub,written⟩ := writes a enc
  exact ⟨pub,⟨mediaOfRows children _ _ fs inode fault distinct budget written⟩⟩

theorem readRefines {fs : Inodes} {inode : Nat → Nat} (fault : Nat → ReplicaSize.Row)
    {i} (good : inode i ∉ fs.bad) {file bytes : alloc.vec.Vec Std.U8}
    (obs : fs.observed (inode i) = some file) (n : Word) (stat : n.val = file.val.length)
    (read : ReadChunks (n.val+1) file.val bytes.val) :
    observedRows fs inode fault i = (some n,some bytes) := by
  have len := chunksLength read
  have eq := belowLimit read (by omega)
  have same : bytes = file := by
    cases bytes; cases file; simp; apply Slice.ext; exact eq
  have size : fileSize file = n := by
    apply UScalar.eq_of_val_eq
    simp [fileSize,stat]
  simp [observedRows,good,obs,same,size]

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
