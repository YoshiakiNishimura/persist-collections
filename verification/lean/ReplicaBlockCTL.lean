import ReplicaBlockNames
import ReplicaFolderIO
import ReplicaAssembly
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
namespace HeldRoot

variable {d : Storage} {fs : Inodes}

theorem writesFromSteps {live : Nat → Prop} {paths : PartPaths live}
    {fresh p os n xs s u} (steps : PartSteps paths d fresh p os n xs s u) :
    ∃ rs, writeEdits d n (originsAt fresh p os n xs) (xs.map toEdit) = some rs := by
  induction steps with
  | nil => exact ⟨[],rfl⟩
  | @cons n x xs s t u hn hx one rest ih =>
    obtain ⟨tail,done⟩ := ih
    have success := (slotSuccess (d.attempts n) (partFrame fresh p os n x hn hx) d.five).mpr
      (fun j hj => orderedAccepted one rfl (j := j) (Nat.zero_le _) (by simpa using hj))
    simp only [originsAt,List.map_cons,writeEdits,done,writeRecord,dite_eq_left hn,dite_eq_left hx]
    unfold partFrame at success
    rw [ite_eq_left success]
    exact ⟨_,rfl⟩

def protectedRowsAt (five : Bool) (names : Children) (path : Nat → Nat → Nat)
    (count k : Nat) := ∃ i < count, k ∈ blockRow five names path i

theorem blockReadCTL {c q w p last} (h : History c q (w,p,running) last)
    {n xs} {old next : Gen} (prior : Live n xs)
    (top : old.1.val = n) (fresh : next.1.val = n+1)
    (kept removed : Bool) (uniform : ∀ y ∈ xs, y.2.1 = next.2.1)
    {tails listing probes}
    {before : Folders} {previous stage : Folder}
    (bound : before old = some previous) (listed : ListsTree (folderParts before) xs)
    (walk : RootWalk (folderCut before next n stage p kept removed) tails listing)
    (metadata : List.Forall₂ MatchesDirent probes listing)
    (attrs : Side → Payload) (decode : Data → Option Replication.Bundle)
    {t diff s os} {live : Nat → Prop} {b : Blocks live d.five}
    {image oldOrigins} {edits : List DiskEdit} {start final}
    (policy : d.five = (winning old next p kept).2.1)
    (kind : (winning old next p kept).2.2 = (if diff then .diff else .log))
    (writer : Writer diff (winning old next p kept).1 s os)
    (items : edits.map toEdit = entries s)
    (orig : originsAt (winning old next p kept).1 image oldOrigins 0 edits = os)
    (steps : PartSteps b.toPartPaths d (winning old next p kept).1 image oldOrigins 0 edits start final)
    (stored : fs.stored = final.bytes)
    (reads : InitialReads (d := d) b start.bytes (winning old next p kept).1 image oldOrigins 0 edits)
    (names : final.names = (chosenFolder previous stage p kept).parts)
    (localBudget : ∀ i, i < edits.length →
      2 * ((blockRow d.five final.names b.name i).map fs.mark).count true < (width d.five).val)
    (run : PrivateRun (protectedRowsAt d.five final.names b.name edits.length) fs.stored t)
    (damage : PartKey → ReplicaSize.Row)
    (f : PairDigest) (pre body : Buffer) (attempt : Nat → ReplicaSeal.Attempt)
    (other : replica.Barrier → Bool) (result : replica.Outcome)
    (inner : Payload → Option Manifest)
    (named : raw pre.val = ReplicaName.name (winning old next p kept))
    (accepted : result ≠ .Rejected)
    (checkedPlan : inner (raw body.val) = some (fullPlan d.crc s os))
    {a} (enc : replica.seal_trailer pairAdapter f pre body = ok a)
    (pub : replica.publish (barriers other (fun i => completed (attempt i) pre body
      (Array.to_slice a))) () d.five = ok (result,()))
    (budget : 2 * faults (fun i => output (attempt i) pre body (Array.to_slice a)) 0
      ((chosenFolder previous stage p kept).rows d.five) < (width d.five).val)
    (codec : decode (raw s.current.val) = some (bundle w n attrs (chosen p kept))) :
    let target := winning old next p kept
    let side := chosen p kept
    let version := MigrationCTL.version w side
    let es := (probes.filter keepProbe).map normalizeProbe
    let tree := folderCut before next n stage p kept removed
    let folder := chosenFolder previous stage p kept
    openScanned tree es = ok (some (target,folder)) ∧
    replica.try_newest decimalProducer ⟨es,none,∅⟩ = ok (.Ok (some target)) ∧
    createPermitted es = ok false ∧
    ∃ (g : Replication.Group Manifest (fullPlan d.crc s os)) (v : Concrete g),
      g.envelope = wire f (ReplicaName.name target) (raw body.val) ∧
      g.decode = dec f (ReplicaName.name target) inner ∧ v.five = target.2.1 ∧
      ∃ (len : Word) (size : Size) (slots : ReplicaVote.Slots),
      len.val = size.val ∧ slots.val = (folder.rows d.five).map (ReplicaSize.gated len) ∧
      v.slots = exactSlots size slots ∧
      ∀ ghost, readFolder tree es b.name (stagedInodes fs t) damage ghost v d =
        ok (some (raw s.current.val)) ∧
      decoded decode target.1.val version.number (some (raw s.current.val)) =
        some (attrs side,version) ∧ version.value.Valid ∧ Above version last ∧
      AG engine (w,p,recovered side) (guarantee engine last) := by
  have len : edits.length = (entries s).length := by rw [← items,List.length_map]
  have nonempty : 0 < edits.length := by rw [len]; simp [entries]
  obtain ⟨rs,writes⟩ := writesFromSteps steps
  obtain ⟨l,installed,binding,rows⟩ := deriveBindings steps stored reads nonempty localBudget names
  rw [orig,items] at writes installed
  rw [len] at binding
  have protect : ∀ i, i < (entries s).length → ∀ k ∈ l.ids i,
      protectedRowsAt d.five final.names b.name edits.length k := by
    intro i hi k hk
    rw [← len] at hi
    exact ⟨i,hi,by rw [names,← rows i hi]; exact hk⟩
  exact folderReadCTL h prior top fresh kept removed uniform bound listed walk metadata
    attrs decode policy kind writer writes installed protect run damage b.name binding
    f pre body attempt other result inner named accepted checkedPlan enc pub budget codec

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
