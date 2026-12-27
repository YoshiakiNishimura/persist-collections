import ReplicaFolderMedia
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

/-- The manifest stage may affect only its own newly created objects. -/
inductive ManifestWrites (ids : List Nat) (start : Nat → Item) : (Nat → Item) → Prop where
  | initial : ManifestWrites ids start start
  | write {disk k} (prior : ManifestWrites ids start disk) (member : k ∈ ids) (data : Item) :
      ManifestWrites ids start (Function.update disk k data)

theorem outsideManifest {ids start disk} (writes : ManifestWrites ids start disk)
    {k} (apart : k ∉ ids) : disk k = start k := by
  induction writes with
  | initial => rfl
  | @write disk i prior member data ih =>
    exact (Function.update_of_ne (show k ≠ i from fun h => apart (h ▸ member)) _ _).trans ih

def partView (fs : Inodes) (ids : List Nat) (start : Nat → Item)
    (writes : ManifestWrites ids start fs.stored) : Inodes where
  bad := fs.bad
  stored := start
  observed k := if k ∈ ids then start k else fs.observed k
  stable k good := by
    split
    · rfl
    next apart => exact (fs.stable k good).trans (outsideManifest writes apart)

def Separate (children : Children) (ids : List Nat) :=
  ∀ path target, children path = some target → target.id ∉ ids

theorem partViewSlots {live : Nat → Prop} {d : Storage} {fs ids start}
    (writes : ManifestWrites ids start (Inodes.stored fs))
    {tree : PublicTree} {target : Gen} {children}
    (lookup : tree target = some children) (apart : Separate children ids)
    (b : Blocks live d.five) (j : Nat) :
    publicSlots d (partView fs ids start writes) b tree target j =
      publicSlots d fs b tree target j := by
  unfold publicSlots
  apply List.map_congr_left
  intro i _
  cases h : children (b.name j i) with
  | none => simp [lookup,h]
  | some obj => simp [lookup,h,partView,apart _ _ h]

def SharedParts (fs : Inodes) (ids : List Nat) (d : Storage) (target : Gen)
    (tree : PublicTree) (children : Children) (s : ChainImage) (os : List Word) : Prop :=
  ∃ (live : Nat → Prop) (b : Blocks live d.five) (prior : PriorImage)
    (old : List Word) (xs : List DiskEdit) (start final : Staging),
    xs.map toEdit = entries s ∧ originsAt target.1 prior old 0 xs = os ∧
    PartSteps b.toPartPaths d target.1 prior old 0 xs start final ∧
    final.names = children ∧ ManifestWrites ids final.bytes fs.stored ∧
    InitialReads (d := d) b start.bytes target.1 prior old 0 xs ∧
    (∀ j, j < xs.length → (d.observed j).val = publicSlots d fs b tree target j)

theorem sharedTrace {d target tree children s os fs ids}
    (lookup : tree target = some children) (apart : Separate children ids)
    (parts : SharedParts fs ids d target tree children s os)
    (budget : 2 * fs.bad.length < (width d.five).val) :
    DirectoryTrace d target tree children s os := by
  obtain ⟨live,b,p,old,xs,start,final,items,orig,steps,names,writes,reads,obs⟩ := parts
  refine ⟨live,b,p,old,xs,start,final,partView fs ids final.bytes writes,items,orig,steps,
    names,rfl,reads,?_,budget⟩
  intro j hj
  exact (obs j hj).trans (partViewSlots writes lookup apart b j).symm

theorem sharedEvidence (tree : Folders) (target : Gen) (folder : Folder)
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
      (writes : ∀ a, replica.seal_trailer pairAdapter f pre body = ok a →
        let trailer := Array.to_slice a
        replica.publish (barriers other (fun i => completed (attempt i) pre body trailer))
          () d.five = ok (result,()) ∧
        ∃ media : ManifestMedia folder d.five (fun i => output (attempt i) pre body trailer),
          let ids := (List.range (width d.five).val).map media.inode
          Separate folder.parts ids ∧
          SharedParts media.fs ids d target (folderParts tree) folder.parts s os) :
    FolderEvidence tree target folder inner decode expected := by
  obtain ⟨a,tr,_⟩ := trailerSpec (f (raw pre.val) (raw body.val))
  have encoded : replica.seal_trailer pairAdapter f pre body = ok a := by
    simp only [replica.seal_trailer,pairAdapter,bind_ok,tr]
  obtain ⟨pub,media,apart,parts⟩ := writes a encoded
  have found : folderParts tree target = some folder.parts := by simp [folderParts,lookup]
  have trace := sharedTrace found apart parts media.budget
  refine folderFromMedia tree target folder inner decode expected diff s os d kind writer
    trace policy codec f pre body attempt other result named accepted checked ?_
  intro actual enc
  rw [encoded,Result.ok.injEq] at enc
  subst actual
  exact ⟨pub,⟨media⟩⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
