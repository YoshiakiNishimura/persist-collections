import ReplicaPrevious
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

theorem priorSourceCTL {c q w last}
    (h : History c q (w,MigrationCTL.Phase.pinned,running) last)
    {diff head s} {d : Storage} {live : Nat → Prop} {b : Blocks live d.five}
    {fresh p old initial parts} {xs : List DiskEdit} {fs : Inodes}
    (items : xs.map toEdit = entries s)
    (steps : PartSteps b.toPartPaths d fresh p old 0 xs (beginStage initial) parts)
    (initialReads : InitialReads (d := d) b initial fresh p old 0 xs)
    (observed : ∀ j, j < xs.length → (d.observed j).val = resolveParts (d := d) fs b parts j)
    (budget : 2 * fs.bad.length < (width d.five).val)
    (writer : Writer diff head s (originsAt fresh p old 0 xs))
    (f : PairDigest) (pre body : Buffer) (attempt : Nat → Attempt)
    (other : replica.Barrier → Bool) (result : replica.Outcome)
    (accepted : result ≠ .Rejected)
    (inner : Payload → Option Manifest)
    (checked : inner (raw body.val) = some (fullPlan d.crc s (originsAt fresh p old 0 xs)))
    (limit : Size) (readerLimit : limit.val = vecLimit)
    (original synced : DiskBytes) (disk : asItems original = parts.bytes)
    (published : ∀ a, replica.seal_trailer pairAdapter f pre body = ok a →
      replica.publish (diskPublisher pre body (Array.to_slice a) attempt (b.floor + 5*xs.length)
        (checkedStage pre.len body.len limit other)) original d.five = ok (result,synced))
    {staging nextPre nextBody nextTrailer nextAttempt nextBase nextOther start final}
    (trace : StagingTrace (fun k => k < b.floor + 5*xs.length + (width d.five).val)
      (beginStage (asItems synced)) staging)
    (startFiles : asItems start = staging.bytes)
    (rejected : replica.publish
      (diskPublisher nextPre nextBody nextTrailer nextAttempt nextBase nextOther)
      start d.five = ok (.Rejected,final))
    (stored : fs.stored = asItems final)
    (folder : Folder)
    (reads : ∀ i, i < (width d.five).val → b.floor + 5*xs.length+i ∉ fs.bad →
      ∃ (n : Word) (file bytes : alloc.vec.Vec Std.U8),
        fs.observed (b.floor + 5*xs.length+i) = some file ∧ (folder.manifest i).1 = some n ∧
        n.val = file.val.length ∧ ReadChunks (n.val+1) file.val bytes.val ∧
        (folder.manifest i).2 = some bytes)
    (attrs : Side → Data) (decode : Data → Option Replication.Bundle)
    (codec : decode (raw s.current.val) = some (Replication.bundle w head.val attrs .source)) :
    let v := MigrationCTL.version w .source
    (∃ (g : Replication.Group Manifest (fullPlan d.crc s (originsAt fresh p old 0 xs))) (vote : Concrete g),
      vote.five = d.five ∧ readFull vote head diff d = ok (some (raw s.current.val)) ∧
      decoded decode head.val v.number (some (raw s.current.val)) = some (attrs .source,v)) ∧
    v.value.Valid ∧ Above v last ∧
    AG engine (w,MigrationCTL.Phase.pinned,recovered .source) (guarantee engine last) := by
  intro v
  have keep := protectFiles trace startFiles rejected stored
  have manifest : StagedPlan d.five (fullPlan d.crc s (originsAt fresh p old 0 xs)) := by
    refine .staged f pre body attempt (checkedStage pre.len body.len limit other) result
      (folder.rows d.five) (by simp [Folder.rows]) accepted inner checked ?_
    intro a enc
    have pub := (publishSequence (published a enc) accepted).2
    have fits := acceptedCapacity f pre body limit other _ pub accepted
    rw [readerLimit] at fits
    exact ⟨pub,protectedManifest budget (keep.restrict (by
      rintro k ⟨i,hi,rfl⟩; omega)) enc (published a enc) accepted
      (fits.trans (Nat.div_le_self _ _)) rfl reads⟩
  obtain ⟨a,enc,_⟩ := commitGroup f pre body d.five attempt other result (folder.rows d.five)
    (by simp [Folder.rows]) accepted inner checked
  have seq := (publishSequence (published a enc) accepted).1
  have prior : Protects (fun k => k < b.floor + 5*xs.length) parts.bytes fs := by
    intro k hk occ
    have same : asItems synced k = parts.bytes k := by
      rw [(sequenceStore seq).1,disk]
      apply outsideManifest (confined _ _ _ _ _ (Nat.le_refl _))
      simp [manifestIds]
      intros
      omega
    exact (keep k (by omega) (by rw [same]; exact occ)).trans same
  obtain ⟨rs,run,survive⟩ := traceFacts (priorTrace items steps initialReads observed prior budget)
  obtain ⟨g,vote,wide⟩ := renewVote manifest
  have read := (fullRead writer run survive vote).2
  have good := StrategyWrites.bridge engine (erase h) .source
    (Replication.allowed MigrationCTL.Phase.pinned false)
  have media : MigrationCTL.decode (Replication.bundle w head.val attrs .source).media =
      some v.value := good.2.1.1
  refine ⟨⟨g,vote,wide,read,?_⟩,good.2.1.2.1,(restartSafety h false).1,(restartSafety h false).2⟩
  have number : (Replication.bundle w head.val attrs .source).generation = head.val := by
    simp [Replication.bundle]
  simp [decoded,codec,number,media]
  rfl

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
