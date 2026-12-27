import ReplicaNamedAdvance
import ReplicaNamedPrior
import ReplicaBlockCTL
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

structure NamedRound where
  head : Word
  bytes : Buffer
  store : Storage
  files : Contents
  plan : Manifest
  group : Replication.Group Manifest plan
  vote : Concrete group

def Ready (diff : Bool) (r : NamedRound) :=
  ∃ s os rs m extra, Writer diff r.head s os ∧ s.current = r.bytes ∧
    r.plan = fullPlan r.store.crc s os ∧ r.vote.five = r.store.five ∧
    (∀ i j, PartMedia.attempt m (i,j) = r.store.attempts i j) ∧
    writeEdits r.store 0 os (entries s) = some rs ∧
    retainedList m r.store.five 0 os (entries s) ∧ DirectoryImage m r.files extra

def writtenPlan (d : Storage) (bytes : Buffer) (os : List Word) (xs : List DiskEdit) : Manifest :=
  ⟨bytes.len,d.crc (raw bytes.val),List.zipWith (describe d.crc) os (xs.map toEdit)⟩

theorem readyRead {diff r} (h : Ready diff r) (ghost : Nat → ReplicaVote.Slots) :
    readNamedFull r.files ghost r.vote r.head diff r.store = ok (some (raw r.bytes.val)) := by
  rcases r with ⟨head,bytes,d,files,plan,g,v⟩
  obtain ⟨s,os,rs,m,extra,writer,current,eq,_,trace,writes,keep,dir⟩ := h
  change plan = fullPlan d.crc s os at eq
  change s.current = bytes at current
  subst plan bytes
  exact namedFullRecovery writer trace writes keep dir v ghost

theorem readyStep {diff r} (h : Ready diff r) (ghost : Nat → ReplicaVote.Slots)
    {p : PriorImage} {xs : List DiskEdit} {next : NamedRound}
    (read : readNamedPrior r.files ghost r.vote r.head diff r.store = ok (some p))
    (stage : typedStage diff p.headers p.blocks p.current next.bytes = ok (some xs))
    (inc : r.head.val < next.head.val) (limit : next.bytes.val.length ≤ vecLimit)
    (policy : next.vote.five = next.store.five)
    (planEq : next.plan = writtenPlan next.store next.bytes
      (originsAt next.head p (r.plan.parts.map Descriptor.origin) 0 xs) xs)
    {live : Nat → Prop} {b : Blocks live next.store.five} {start final fs folder}
    (steps : PartSteps b.toPartPaths next.store next.head p
      (r.plan.parts.map Descriptor.origin) 0 xs start final)
    (stored : Inodes.stored fs = final.bytes)
    (reads : InitialReads (d := next.store) b start.bytes next.head p
      (r.plan.parts.map Descriptor.origin) 0 xs)
    (names : final.names = Folder.parts folder)
    (budget : ∀ i, i < xs.length →
      2 * ((blockRow next.store.five final.names b.name i).map fs.mark).count true <
        (width next.store.five).val)
    (damage : PartKey → ReplicaSize.Row)
    (filesEq : next.files = folderFiles folder b.name fs next.store.five xs.length damage) :
    Ready diff next := by
  rcases r with ⟨head,bytes,d,files,plan,g,v⟩
  obtain ⟨s,os,rs,m,extra,writer,current,eq,_,trace,writes,keep,dir⟩ := h
  change plan = fullPlan d.crc s os at eq
  subst plan
  have orig := (votedRecords writer writes v).2.trans (writeShape writes).2
  simp only [orig] at steps reads planEq
  obtain ⟨prior,t,edits,readEq,stageEq,adv,items,_,successor,emit⟩ :=
    advanceFromNames writer trace writes keep dir v ghost next.head inc next.bytes limit
  rw [read,Result.ok.injEq,Option.some.injEq] at readEq
  subst prior
  rw [stage,Result.ok.injEq,Option.some.injEq] at stageEq
  subst edits
  have hist := timelineOk (writerInvariant writer).1
  obtain ⟨u,advEq,same,_⟩ := advanceOk diff s next.bytes hist.1 hist.2
  rw [adv,Result.ok.injEq,Option.some.injEq] at advEq
  subst u
  obtain ⟨rows,_,run⟩ := emit _ _ _ _ _ steps
  have length : xs.length = (entries t).length := by rw [← items,List.length_map]
  obtain ⟨l,installed,binding,_⟩ := deriveBindings steps stored reads
    (by rw [length]; simp [entries]) budget names
  rw [items] at installed
  have retainedRows := retainedFrames (count := xs.length) (by omega)
    (folderResponse folder b.name fs damage) run installed
  rw [folderProjection binding] at filesEq
  refine ⟨t,_,rows,_,manifestFiles folder next.store.five,successor,same,?_,policy,
    fun _ _ => rfl,run,retainedRows,?_⟩
  · rw [planEq,writtenPlan,items,fullPlan,same]
  · rw [filesEq]
    exact imageOfInodes _ _ _ _ (manifestShort _ _)

inductive NamedHistory (diff : Bool) : NamedRound → Prop where
  | initial {r} (start : Ready diff r) : NamedHistory diff r
  | step {r} (past : NamedHistory diff r)
    (ghost : Nat → ReplicaVote.Slots)
    {p : PriorImage} {xs : List DiskEdit} {next : NamedRound}
    (read : readNamedPrior r.files ghost r.vote r.head diff r.store = ok (some p))
    (stage : typedStage diff p.headers p.blocks p.current next.bytes = ok (some xs))
    (inc : r.head.val < next.head.val) (limit : next.bytes.val.length ≤ vecLimit)
    (policy : next.vote.five = next.store.five)
    (planEq : next.plan = writtenPlan next.store next.bytes
      (originsAt next.head p (r.plan.parts.map Descriptor.origin) 0 xs) xs)
    {live : Nat → Prop} {b : Blocks live next.store.five} {start final fs folder}
    (steps : PartSteps b.toPartPaths next.store next.head p
      (r.plan.parts.map Descriptor.origin) 0 xs start final)
    (stored : Inodes.stored fs = final.bytes)
    (reads : InitialReads (d := next.store) b start.bytes next.head p
      (r.plan.parts.map Descriptor.origin) 0 xs)
    (names : final.names = Folder.parts folder)
    (budget : ∀ i, i < xs.length →
      2 * ((blockRow next.store.five final.names b.name i).map fs.mark).count true <
        (width next.store.five).val)
    (damage : PartKey → ReplicaSize.Row)
    (filesEq : next.files = folderFiles folder b.name fs next.store.five xs.length damage) : NamedHistory diff next

theorem historyReady {diff r} (history : NamedHistory diff r) : Ready diff r := by
  induction history with
  | initial start => exact start
  | step past ghost read stage inc limit policy planEq steps stored reads names budget damage filesEq ih =>
    exact readyStep ih ghost read stage inc limit policy planEq steps stored reads names budget damage filesEq

theorem historyRead {diff r} (history : NamedHistory diff r) (ghost : Nat → ReplicaVote.Slots) :
    readNamedFull r.files ghost r.vote r.head diff r.store = ok (some (raw r.bytes.val)) ∧
    ∃ p, readNamedPrior r.files ghost r.vote r.head diff r.store = ok (some p) ∧
      p.current = r.bytes := by
  have h := historyReady history
  refine ⟨readyRead h ghost,?_⟩
  rcases r with ⟨head,bytes,d,files,plan,g,v⟩
  obtain ⟨s,os,rs,m,extra,writer,current,eq,_,trace,writes,keep,dir⟩ := h
  change plan = fullPlan d.crc s os at eq
  subst plan
  obtain ⟨p,read,_,_,same,_⟩ := priorFromNames writer trace writes keep dir v ghost
  exact ⟨p,read,same.trans current⟩

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
