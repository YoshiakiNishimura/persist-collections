import ReplicaTwoCuts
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

inductive SlotIO (expected : Size) : Item → Item → Prop where
  | missing : SlotIO expected none none
  | read (file bytes : alloc.vec.Vec Std.U8) (statSize : Word) (actual : Size)
      (regular : Bool) (isFile : regular = true)
      (size : statSize.val = file.val.length) (matchesSize : statSize.val = expected.val)
      (fits : expected.val ≤ vecLimit)
      (chunks : ReadChunks (statSize.val+1) file.val bytes.val)
      (length : actual.val = bytes.val.length) :
      SlotIO expected (some file)
        (if regular && decide (statSize.val = expected.val) then
          if replica.final_len actual expected = ok true then some bytes else none
         else none)

theorem slotExact {expected file out} (io : SlotIO expected file out) :
    out = file := by
  cases io with
  | missing => rfl
  | read file bytes statSize actual regular isFile size matchesSize fits chunks length =>
    have len := chunksLength chunks
    have eq := belowLimit chunks (by omega)
    have same : bytes = file := by
      cases bytes
      cases file
      congr 1
      apply Slice.ext
      exact eq
    simp [isFile,matchesSize,finalLen,same,show actual.val = expected.val by omega]

theorem rowExact {expected files outputs}
    (io : List.Forall₂ (SlotIO expected) files outputs) : outputs = files := by
  induction io with
  | nil => rfl
  | cons h _ ih => rw [slotExact h,ih]

theorem slotIOCTL {c q w last}
    (h : History c q (w,MigrationCTL.Phase.pinned,running) last)
    {diff s} {before names n} {x next : Gen} {removed pending ys} {d : Storage} {live : Nat → Prop} {b : Blocks live d.five}
    {p old initial parts} {xs : List DiskEdit} {fs : Inodes}
    (items : xs.map toEdit = entries s)
    (steps : PartSteps b.toPartPaths d x.1 p old 0 xs (beginStage initial) parts)
    (initialReads : InitialReads (d := d) b initial x.1 p old 0 xs)
    (prior : Live n names) (listed : ListsTree before names)
    (fresh : x.1.val = n+1)
    (order : (cut names x n .cleanup true removed).Perm ys)
    (expected : Nat → Size)
    (observe : ∀ y, replica.newest source ys = ok (some y) →
      ∀ j, j < xs.length → List.Forall₂ (SlotIO (expected j))
        (publicSlots d fs b (pinnedTree before x next n parts removed pending) y j) (d.observed j).val)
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
  exact twoCutCTL h items steps initialReads prior listed fresh order
    (next := next) (pending := pending) (fun y run j hj => rowExact (observe y run j hj))
    budget writer f pre body attempt other result accepted inner checked limit readerLimit
    original synced disk published trace startFiles rejected stored folder reads attrs decode codec

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
