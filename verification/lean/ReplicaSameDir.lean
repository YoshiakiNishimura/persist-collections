import ReplicaFrameIO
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

theorem relativeManifest {fd start final} (steps : DirSteps fd start final) :
    final.manifests fd = start.manifests fd := by
  induction steps with
  | pin => rfl
  | rename _ _ _ ih => exact ih
  | edit _ _ _ _ ih => exact ih
  | manifestEdit _ _ apart _ ih => simpa [Ne.symm apart] using ih

def ManifestHandle (root : DirStore) (fd : Nat) (fs : Inodes) (base i : Nat)
    (row : ReplicaSize.Row) :=
  ∃ (atOpen : DirStore) (obj : Target) (later : Staging)
    (n : Word) (file bytes : alloc.vec.Vec Std.U8),
    DirSteps fd root atOpen ∧ (root.manifests fd i).map Target.id = some (base+i) ∧
    atOpen.manifests fd i = some obj ∧
    WhileOpen obj.id ⟨atOpen.manifests fd,fs.observed⟩ later ∧
    later.bytes obj.id = some file ∧ row.1 = some n ∧
    n.val = file.val.length ∧ ReadChunks (n.val+1) file.val bytes.val ∧ row.2 = some bytes

theorem handleManifest {root fd fs base i row}
    (io : ManifestHandle root fd fs base i row) :
    ∃ (n : Word) (file bytes : alloc.vec.Vec Std.U8),
      fs.observed (base+i) = some file ∧ row.1 = some n ∧
      n.val = file.val.length ∧ ReadChunks (n.val+1) file.val bytes.val ∧ row.2 = some bytes := by
  obtain ⟨atOpen,obj,later,n,file,bytes,steps,slot,opened,held,data,rest⟩ := io
  rw [relativeManifest steps] at opened
  rw [opened,Option.map_some,Option.some.injEq] at slot
  rw [handleContent held] at data
  exact ⟨n,file,bytes,by rw [← slot]; exact data,rest⟩

theorem sameDirCTL {c q w last}
    (h : History c q (w,MigrationCTL.Phase.pinned,running) last)
    {diff s} {before names n} {x next : Gen} {removed pending ys} {d : Storage} {live : Nat → Prop} {b : Blocks live d.five}
    {p old initial parts} {xs : List DiskEdit} {fs : Inodes}
    (items : xs.map toEdit = entries s)
    (steps : PartSteps b.toPartPaths d x.1 p old 0 xs (beginStage initial) parts)
    (initialReads : InitialReads (d := d) b initial x.1 p old 0 xs)
    (prior : Live n names) (listed : ListsTree before names)
    (fresh : x.1.val = n+1)
    (order : (cut names x n .cleanup true removed).Perm ys)
    {root : DirStore} {fd : Nat} {during : Nat → Nat → DirStore}
    (tree : root.tree = pinnedTree before x next n parts removed pending)
    (opened : root.parent x = some fd)
    (held : ∀ j, j < xs.length → ∀ i, i < (width d.five).val → DirSteps fd root (during j i))
    (observe :
      ∀ j, j < xs.length → ∀ size,
        FrameAt (fullPlan d.crc s (originsAt x.1 p old 0 xs)).parts j size →
        List.Forall₂ (HandleIO size)
        (relativeSlots d fs b during fd j) (d.observed j).val)
    (budget : 2 * fs.bad.length < (width d.five).val)
    (writer : Writer diff x.1 s (originsAt x.1 p old 0 xs))
    (f : PairDigest) (pre body : Buffer) (attempt : Nat → Attempt)
    (other : replica.Barrier → Bool) (result : replica.Outcome)
    (accepted : result ≠ .Rejected)
    (inner : Payload → Option Manifest)
    (checked : inner (raw body.val) = some (fullPlan d.crc s (originsAt x.1 p old 0 xs)))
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
      ManifestHandle root fd fs (b.floor + 5*xs.length) i (folder.manifest i))
    (attrs : Side → Data) (decode : Data → Option Replication.Bundle)
    (codec : decode (raw s.current.val) = some (Replication.bundle w x.1.val attrs .source)) :
    let v := MigrationCTL.version w .source
    replica.newest source ys = ok (some x) ∧
    (∃ (g : Replication.Group Manifest (fullPlan d.crc s (originsAt x.1 p old 0 xs))) (vote : Concrete g),
      vote.five = d.five ∧ readFull vote x.1 diff d = ok (some (raw s.current.val)) ∧
      decoded decode x.1.val v.number (some (raw s.current.val)) = some (attrs .source,v)) ∧
    v.value.Valid ∧ Above v last ∧
    AG engine (w,MigrationCTL.Phase.pinned,recovered .source) (guarantee engine last) := by
  refine frameIOCTL h items steps initialReads prior listed fresh order
    (next := next) (pending := pending) ?_ budget writer f pre body attempt other result
    accepted inner checked limit readerLimit original synced disk published trace startFiles
    rejected stored folder (fun i hi good => handleManifest (reads i hi good)) attrs decode codec
  intro y run j hj size frame
  obtain ⟨out,run',mx⟩ := headSpec ys
  rw [run,Result.ok.injEq] at run'
  subst out
  have valid := Live.enumerate (atCut prior x fresh .cleanup true removed) order
  have mem := order.mem_iff.mpr mx.1
  have id : y.1.val = n+1 := by
    have upper := (ReplicaNamespace.invariant valid).2.1 y mx.1
    have lower := mx.2 x (order.mem_iff.mp (by cases removed <;> simp [cut,Replication.visible,fresh]))
    change y.1.val ≤ n+1 at upper
    omega
  have eq : y = x := (selectedChildren prior listed x fresh parts.names .cleanup true removed
    mem id).1
  subst y
  rw [← tree]
  exact pinnedSlots opened (held j hj) (observe j hj size frame)

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
