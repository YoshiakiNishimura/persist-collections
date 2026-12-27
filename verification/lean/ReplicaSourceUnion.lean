import ReplicaSourceFiles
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

def Protects (live : Nat → Prop) (initial : Nat → Item) (fs : Inodes) :=
  ∀ k, live k → initial k ≠ none → fs.stored k = initial k

theorem Protects.restrict {live small initial fs} (h : Protects live initial fs)
    (sub : ∀ k, small k → live k) : Protects small initial fs :=
  fun k hk => h k (sub k hk)

theorem protectFiles {live initial staging fs pre body trailer attempt base other start five result final}
    (trace : StagingTrace live (beginStage initial) staging)
    (startFiles : asItems start = staging.bytes)
    (publish : replica.publish (diskPublisher pre body trailer attempt base other)
      start five = ok (result,final))
    (stored : Inodes.stored fs = asItems final) : Protects live initial fs := by
  intro k hk occupied
  have same : asItems start k = initial k := by
    rw [startFiles]
    exact traceSafe trace hk
  rw [stored,retainedFiles publish k (by rw [same]; exact occupied),same]

def liveSource {fs d} (layout : Layout fs d) (count base : Nat) (k : Nat) :=
  (∃ j < count, k ∈ layout.ids j) ∨ ∃ i < (width d.five).val, k = base+i

theorem protectedManifest {initial fs base folder f pre body a other result}
    {d : Storage} (budget : 2 * (Inodes.bad fs).length < (width d.five).val) {attempt : Nat → Attempt} {original synced : DiskBytes}
    (protectedFiles : Protects (fun k => ∃ i < (width d.five).val, k = base+i) initial fs)
    (encoded : replica.seal_trailer pairAdapter f pre body = ok a)
    (run : replica.publish (diskPublisher pre body (Array.to_slice a) attempt base other)
      original d.five = ok (result,synced))
    (accepted : result ≠ .Rejected)
    (fits : (wire f (raw pre.val) (raw body.val)).length ≤ Usize.max)
    (initialDisk : initial = asItems synced)
    (reads : ∀ i, i < (width d.five).val → base+i ∉ fs.bad →
      ∃ (n : Word) (file bytes : alloc.vec.Vec Std.U8),
        fs.observed (base+i) = some file ∧ (Folder.manifest folder i).1 = some n ∧
        n.val = file.val.length ∧ ReadChunks (n.val+1) file.val bytes.val ∧
        (folder.manifest i).2 = some bytes) :
    let out := fun i => output (attempt i) pre body (Array.to_slice a)
    2 * faults out 0 (folder.rows d.five) < (folder.rows d.five).length := by
  intro out
  obtain ⟨seq,pub⟩ := publishSequence run accepted
  obtain ⟨_,written⟩ := acceptedStore encoded pub accepted fits (asItems original) base
  have retained : ∀ i, i < (width d.five).val →
      (fs.stored (base+i)).map (fun v => v.val) = some (out i) := by
    intro i hi
    have before : (initial (base+i)).map (fun v => v.val) = some (out i) := by
      rw [initialDisk,(sequenceStore seq).1]
      exact (written i hi).1
    have occupied : initial (base+i) ≠ none := by
      intro missing
      simp [missing] at before
    rw [protectedFiles (base+i) ⟨i,hi,rfl⟩ occupied]
    exact before
  let media : ManifestMedia folder d.five out :=
    ⟨fs,fun i => base+i,fun _ _ _ _ => Nat.add_left_cancel,budget,retained,reads⟩
  simpa [Folder.rows] using mediaBudget media

theorem retainedManifest {initial fs d count base folder f pre body a other result}
    {layout : Layout fs d} {attempt : Nat → Attempt} {original synced : DiskBytes}
    (protectedFiles : Protects (liveSource layout count base) initial fs)
    (encoded : replica.seal_trailer pairAdapter f pre body = ok a)
    (run : replica.publish (diskPublisher pre body (Array.to_slice a) attempt base other)
      original d.five = ok (result,synced))
    (accepted : result ≠ .Rejected)
    (fits : (wire f (raw pre.val) (raw body.val)).length ≤ Usize.max)
    (initialDisk : initial = asItems synced)
    (reads : ∀ i, i < (width d.five).val → base+i ∉ fs.bad →
      ∃ (n : Word) (file bytes : alloc.vec.Vec Std.U8),
        fs.observed (base+i) = some file ∧ (Folder.manifest folder i).1 = some n ∧
        n.val = file.val.length ∧ ReadChunks (n.val+1) file.val bytes.val ∧
        (folder.manifest i).2 = some bytes) :
    let out := fun i => output (attempt i) pre body (Array.to_slice a)
    2 * faults out 0 (folder.rows d.five) < (folder.rows d.five).length := by
  exact protectedManifest layout.budget (protectedFiles.restrict (fun _ h => .inr h))
    encoded run accepted fits initialDisk reads

theorem sourceUnionCTL {c q w last}
    (h : History c q (w,MigrationCTL.Phase.pinned,running) last)
    {diff head s os rs} {d : Storage}
    (writer : Writer diff head s os) (run : writeEdits d 0 os (entries s) = some rs)
    {fs base} {layout : Layout fs d}
    (f : PairDigest) (pre body : Buffer) (attempt : Nat → Attempt)
    (other : replica.Barrier → Bool) (result : replica.Outcome)
    (accepted : result ≠ .Rejected)
    (inner : Payload → Option Manifest)
    (checked : inner (raw body.val) = some (fullPlan d.crc s os))
    (limit : Size) (readerLimit : limit.val = vecLimit)
    (original synced : DiskBytes)
    (published : ∀ a, replica.seal_trailer pairAdapter f pre body = ok a →
      replica.publish (diskPublisher pre body (Array.to_slice a) attempt base
        (checkedStage pre.len body.len limit other)) original d.five = ok (result,synced))
    {staging nextPre nextBody nextTrailer nextAttempt nextBase nextOther start final}
    (trace : StagingTrace (liveSource layout (entries s).length base)
      (beginStage (asItems synced)) staging)
    (startFiles : asItems start = staging.bytes)
    (rejected : replica.publish
      (diskPublisher nextPre nextBody nextTrailer nextAttempt nextBase nextOther)
      start d.five = ok (.Rejected,final))
    (stored : fs.stored = asItems final)
    (sourceRows : AtRestart (asItems synced) layout 0 os (entries s))
    (folder : Folder)
    (reads : ∀ i, i < (width d.five).val → base+i ∉ fs.bad →
      ∃ (n : Word) (file bytes : alloc.vec.Vec Std.U8),
        fs.observed (base+i) = some file ∧ (folder.manifest i).1 = some n ∧
        n.val = file.val.length ∧ ReadChunks (n.val+1) file.val bytes.val ∧
        (folder.manifest i).2 = some bytes)
    (attrs : Side → Data) (decode : Data → Option Replication.Bundle)
    (codec : decode (raw s.current.val) = some (Replication.bundle w head.val attrs .source)) :
    let v := MigrationCTL.version w .source
    (∃ (g : Replication.Group Manifest (fullPlan d.crc s os)) (vote : Concrete g),
      vote.five = d.five ∧ readFull vote head diff d = ok (some (raw s.current.val)) ∧
      decoded decode head.val v.number (some (raw s.current.val)) = some (attrs .source,v)) ∧
    v.value.Valid ∧ Above v last ∧
    AG engine (w,MigrationCTL.Phase.pinned,recovered .source) (guarantee engine last) := by
  intro v
  have keep := protectFiles trace startFiles rejected stored
  have installed : Installed layout 0 os (entries s) := by
    apply intactInstall _ (by simp : 0 + (entries s).length ≤ (entries s).length) sourceRows
    intro k hk
    obtain ⟨j,hi,mem⟩ := hk
    exact keep k (.inl ⟨j,hi,mem⟩) (sourceOccupied sourceRows run j (by omega) (by omega) k mem)
  have manifest : StagedPlan d.five (fullPlan d.crc s os) := by
    refine .staged f pre body attempt (checkedStage pre.len body.len limit other) result
      (folder.rows d.five) (by simp [Folder.rows]) accepted inner checked ?_
    intro a enc
    have pub := (publishSequence (published a enc) accepted).2
    have fits := acceptedCapacity f pre body limit other _ pub accepted
    rw [readerLimit] at fits
    exact ⟨pub,protectedManifest layout.budget (keep.restrict (fun _ h => .inr h)) enc (published a enc) accepted
      (fits.trans (Nat.div_le_self _ _)) rfl reads⟩
  obtain ⟨g,vote,width,read⟩ := inodeRestart writer run installed manifest
  have good := StrategyWrites.bridge engine (erase h) .source
    (Replication.allowed MigrationCTL.Phase.pinned false)
  have media : MigrationCTL.decode (Replication.bundle w head.val attrs .source).media =
      some v.value := good.2.1.1
  refine ⟨⟨g,vote,width,read,?_⟩,good.2.1.2.1,(restartSafety h false).1,(restartSafety h false).2⟩
  have number : (Replication.bundle w head.val attrs .source).generation = head.val := by
    simp [Replication.bundle]
  simp [decoded,codec,number,media]
  rfl

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
