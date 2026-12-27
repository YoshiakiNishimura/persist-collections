import ReplicaManifestStore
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

def BelowNames (s : Staging) (limit : Nat) :=
  ∀ path target, s.names path = some target → target.id < limit

theorem attemptBelow {s path old fresh a frame t result limit}
    (effect : AttemptEffect s path old fresh a frame t result)
    (before : BelowNames s limit) (base : old < limit) (alloc : fresh < limit) :
    BelowNames t limit := by
  intro k target h
  by_cases eq : k = path
  · subst k
    unfold AttemptEffect at effect
    dsimp only at effect
    split at effect
    · rw [effect.1] at h
      cases link : a.linked <;> simp [attach,link] at h
      · exact before _ _ h
      · subst target; exact base
    · split at effect
      · obtain ⟨_,_,_,_,_,_,stored,_⟩ := effect
        simp [stored,storePrefix] at h
        subst target; exact alloc
      · rw [effect.1] at h
        cases link : a.linked <;> cases del : a.removed <;>
          simp [unbind,attach,link,del] at h
        · exact before _ _ h
        · exact before _ _ h
        · subst target; exact base
  · rw [otherName effect eq] at h
    exact before _ _ h

theorem slotsBelow {p i n s t code limit} (steps : OrderedSlots p i n s t code)
    (before : BelowNames s limit)
    (bound : ∀ j, i ≤ j → j < i+n → p.old j < limit ∧ p.fresh j < limit) :
    BelowNames t limit := by
  induction steps with
  | done => exact before
  | stop effect _ =>
    obtain ⟨base,alloc⟩ := bound _ le_rfl (by omega)
    exact attemptBelow effect before base alloc
  | more effect _ _ ih =>
    obtain ⟨base,alloc⟩ := bound _ le_rfl (by omega)
    exact ih (attemptBelow effect before base alloc) (fun j lo hi => bound j (by omega) (by omega))

theorem partsBelow {live d} {b : Blocks live (Storage.five d)} {fresh p os n xs s u}
    (steps : PartSteps b.toPartPaths d fresh p os n xs s u)
    (before : BelowNames s (b.floor + 5*n)) :
    BelowNames u (b.floor + 5*(n+xs.length)) := by
  induction steps with
  | nil => exact before
  | @cons n x xs s t u hn hx one rest ih =>
    rw [List.length_cons,show n+(xs.length+1) = n+1+xs.length by omega]
    apply ih
    apply slotsBelow one
    · exact fun path obj h => Nat.lt_of_lt_of_le (before path obj h) (by omega)
    intro j _ hi
    rw [Nat.zero_add] at hi
    have w : (width d.five).val ≤ 5 := by cases d.five <;> decide
    have old := b.below n j hi
    change b.old n j < _ ∧ b.fresh n j < _
    simp only [b.offsets]
    omega

theorem stagedEvidence (tree : Folders) (target : Gen) (folder : Folder)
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
      (fits : (wire f (raw pre.val) (raw body.val)).length ≤ Usize.max)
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
        replica.publish (barriers other (fun i => completed (attempt i) pre body trailer))
          () d.five = ok (result,()) ∧
        fs.stored = putSlots final.bytes (b.floor + 5*xs.length)
          (fun i => output (attempt i) pre body trailer) (width d.five).val) :
    FolderEvidence tree target folder inner decode expected := by
  have below := partsBelow steps (by simp [BelowNames,beginStage])
  rw [Nat.zero_add] at below
  refine sharedEvidence tree target folder inner decode expected diff s os d kind writer
    lookup policy codec f pre body attempt other result named accepted checked ?_
  intro a enc
  obtain ⟨pub,disk⟩ := writes a enc
  obtain ⟨media,store,ids,apart,confinement⟩ := storedMedia enc pub accepted fits final.bytes
    (b.floor + 5*xs.length) folder fs (by rw [← names]; exact below) disk budget reads
  refine ⟨pub,media,?_⟩
  dsimp only
  rw [ids,store]
  exact ⟨apart,live,b,prior,old,xs,beginStage initial,final,items,orig,steps,names,
    confinement,loads,observed⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
