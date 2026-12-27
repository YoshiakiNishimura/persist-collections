import ReplicaJoint
import ReplicaDirectory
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

def pinnedTree (before : PublicTree) (x next : Gen) (n : Nat) (parts : Staging)
    (removed : Bool) (pending : Children) :=
  directoryCut (directoryCut before x n parts.names .cleanup true removed)
    next (n+1) pending .pinned false false

theorem pinnedRows {before xs n} (prior : Live n xs) (listed : ListsTree before xs)
    {x next : Gen} (fresh : x.1.val = n+1) {parts : Staging} {removed pending ys}
    (order : (cut xs x n .cleanup true removed).Perm ys)
    {live : Nat → Prop} {d : Storage} {fs : Inodes} {b : Blocks live d.five} {count : Nat}
    (observe : ∀ y, replica.newest source ys = ok (some y) →
      ∀ j, j < count → (d.observed j).val =
        publicSlots d fs b (pinnedTree before x next n parts removed pending) y j) :
    replica.newest source ys = ok (some x) ∧
    ∀ j, j < count → (d.observed j).val = resolveParts (d := d) fs b parts j := by
  have valid := Live.enumerate (atCut prior x fresh .cleanup true removed) order
  obtain ⟨_,_,target,mem,id,lt⟩ := ReplicaNamespace.invariant valid
  have chosen := selectedChildren prior listed x fresh parts.names .cleanup true removed
    (order.mem_iff.mpr mem) id
  have eq : target = x := chosen.1
  subst target
  have run : replica.newest source ys = ok (some x) := by
    obtain ⟨out,run,mx⟩ := headSpec ys
    cases out with
    | none => change ys=[] at mx; simp [mx] at mem
    | some y =>
      by_cases same : y = x
      · rwa [same] at run
      exact (not_lt_of_ge (mx.2 x mem) (by rw [id]; exact lt y mx.1 same)).elim
  have lookup : pinnedTree before x next n parts removed pending x = some parts.names :=
    chosen.2.1
  exact ⟨run,fun j hj => (observe x run j hj).trans (publicRead lookup j)⟩

theorem twoCutCTL {c q w last}
    (h : History c q (w,MigrationCTL.Phase.pinned,running) last)
    {diff s} {before names n} {x next : Gen} {removed pending ys} {d : Storage} {live : Nat → Prop} {b : Blocks live d.five}
    {p old initial parts} {xs : List DiskEdit} {fs : Inodes}
    (items : xs.map toEdit = entries s)
    (steps : PartSteps b.toPartPaths d x.1 p old 0 xs (beginStage initial) parts)
    (initialReads : InitialReads (d := d) b initial x.1 p old 0 xs)
    (prior : Live n names) (listed : ListsTree before names)
    (fresh : x.1.val = n+1)
    (order : (cut names x n .cleanup true removed).Perm ys)
    (observe : ∀ y, replica.newest source ys = ok (some y) →
      ∀ j, j < xs.length → (d.observed j).val =
        publicSlots d fs b (pinnedTree before x next n parts removed pending) y j)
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
      ∃ (n : Word) (file bytes : alloc.vec.Vec Std.U8),
        fs.observed (b.floor + 5*xs.length+i) = some file ∧ (folder.manifest i).1 = some n ∧
        n.val = file.val.length ∧ ReadChunks (n.val+1) file.val bytes.val ∧
        (folder.manifest i).2 = some bytes)
    (attrs : Side → Data) (decode : Data → Option Replication.Bundle)
    (codec : decode (raw s.current.val) = some (Replication.bundle w x.1.val attrs .source)) :
    let v := MigrationCTL.version w .source
    replica.newest source ys = ok (some x) ∧
    (∃ (g : Replication.Group Manifest (fullPlan d.crc s (originsAt x.1 p old 0 xs))) (vote : Concrete g),
      vote.five = d.five ∧ readFull vote x.1 diff d = ok (some (raw s.current.val)) ∧
      decoded decode x.1.val v.number (some (raw s.current.val)) = some (attrs .source,v)) ∧
    v.value.Valid ∧ Above v last ∧
    AG engine (w,MigrationCTL.Phase.pinned,recovered .source) (guarantee engine last) := by
  intro v
  obtain ⟨run,rows⟩ := pinnedRows prior listed fresh order observe
  exact ⟨run, priorSourceCTL h items steps initialReads rows budget writer f pre body attempt
    other result accepted inner checked limit readerLimit original synced disk published
    trace startFiles rejected stored folder reads attrs decode codec⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
