import ReplicaDiskSink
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

def asItems (disk : DiskBytes) : Nat → Item := fun k => (disk k).bind byteItem

def slotAction (pre body trailer : Buffer) (a : Attempt) (k : Nat) (disk : DiskBytes) :
    Result (Bool × DiskBytes) := do
  let (done,_,next) ← replica.stage_slot (diskSlot k a.create a.sync) (a.events,disk)
    pre body trailer
  ok (done,next)

def nextDisk (pre body trailer : Buffer) (a : Attempt) (k : Nat) (disk : DiskBytes) :=
  if a.create then Function.update disk k (some (output a pre body trailer)) else disk

theorem runAction (pre body trailer : Buffer) (a : Attempt) (k : Nat) (disk : DiskBytes) :
    slotAction pre body trailer a k disk =
      if disk k = none then ok (completed a pre body trailer,nextDisk pre body trailer a k disk)
      else ok (false,disk) := by
  split
  next free =>
    obtain ⟨_,eq⟩ := diskStage disk k free a pre body trailer
    rw [slotAction,eq,bind_ok]; rfl
  next occupied => rw [slotAction,diskCollision occupied,bind_ok]; rfl

inductive DiskSequence (pre body trailer : Buffer) (attempt : Nat → Attempt)
    (base : Nat) (start : DiskBytes) : Nat → DiskBytes → Prop where
  | empty : DiskSequence pre body trailer attempt base start 0 start
  | write {n disk final} (prior : DiskSequence pre body trailer attempt base start n disk)
      (step : slotAction pre body trailer (attempt n) (base+n) disk = ok (true,final)) :
      DiskSequence pre body trailer attempt base start (n+1) final

theorem sequenceStore {pre body trailer attempt base start n final}
    (h : DiskSequence pre body trailer attempt base start n final) :
    asItems final = putSlots (asItems start) base (fun i => output (attempt i) pre body trailer) n ∧
    (∀ i, i < n → completed (attempt i) pre body trailer = true) ∧
    (∀ i, n ≤ i → final (base+i) = start (base+i)) := by
  induction h with
  | empty => exact ⟨rfl,fun _ h => by omega,fun _ _ => rfl⟩
  | @write n disk final prior step ih =>
    rw [runAction] at step
    split at step
    next free =>
      rw [Result.ok.injEq,Prod.mk.injEq] at step
      obtain ⟨_,_,flags⟩ := completedSpec (attempt n) pre body trailer
      have created := (flags step.1).1
      rw [← step.2,nextDisk,ite_eq_left created]
      refine ⟨?_,?_,?_⟩
      · rw [putSlots,← ih.1]
        funext j
        by_cases eq : j = base+n <;> simp [asItems,eq]
      · intro i hi
        by_cases eq : i = n
        · subst i; exact step.1
        · exact ih.2.1 i (by omega)
      · intro i hi
        rw [Function.update_of_ne (by omega)]
        exact ih.2.2 i (by omega)
    next => simp at step

def diskPublisher (pre body trailer : Buffer) (attempt : Nat → Attempt) (base : Nat)
    (other : replica.Barrier → Bool) : replica.Publication DiskBytes where
  run disk op := match op with
    | .Slot i => slotAction pre body trailer (attempt i.val) (base+i.val) disk
    | _ => ok (other op,disk)

theorem totalAction (pre body trailer : Buffer) (a : Attempt) (k : Nat) (disk : DiskBytes) :
    ∃ done next, slotAction pre body trailer a k disk = ok (done,next) := by
  rw [runAction]
  split <;> exact ⟨_,_,rfl⟩

theorem actionSuccess {pre body trailer a k disk final}
    (step : slotAction pre body trailer a k disk = ok (true,final)) :
    completed a pre body trailer = true := by
  rw [runAction] at step
  split at step <;> simp_all

theorem publishSequence {pre body trailer attempt base other start five result final}
    (run : replica.publish (diskPublisher pre body trailer attempt base other) start five =
      ok (result,final)) (accepted : result ≠ .Rejected) :
    DiskSequence pre body trailer attempt base start (width five).val final ∧
    replica.publish (barriers other (fun i => completed (attempt i) pre body trailer)) () five =
      ok (result,()) := by
  obtain ⟨b0,s0,e0⟩ := totalAction pre body trailer (attempt 0) (base+0) start
  obtain ⟨b1,s1,e1⟩ := totalAction pre body trailer (attempt 1) (base+1) s0
  obtain ⟨b2,s2,e2⟩ := totalAction pre body trailer (attempt 2) (base+2) s1
  obtain ⟨b3,s3,e3⟩ := totalAction pre body trailer (attempt 3) (base+3) s2
  obtain ⟨b4,s4,e4⟩ := totalAction pre body trailer (attempt 4) (base+4) s3
  rw [Nat.add_zero] at e0
  simp [replica.publish,diskPublisher,e0,e1,e2,e3,e4] at run
  cases five <;> simp only [Bool.false_eq_true,ite_false,ite_true] at run
  all_goals
    split_ifs at run <;> simp only [Result.ok.injEq,Prod.mk.injEq] at run <;>
      try exact False.elim (accepted run.1.symm)
  all_goals
    obtain ⟨rfl,rfl⟩ := run
    subst_vars
    constructor
    · first
      | exact .write (.write (.write .empty e0) e1) e2
      | exact .write (.write (.write (.write (.write .empty e0) e1) e2) e3) e4
    · have ok0 := actionSuccess e0
      have ok1 := actionSuccess e1
      have ok2 := actionSuccess e2
      try have ok3 := actionSuccess e3; have ok4 := actionSuccess e4
      simp_all [replica.publish,barriers]

theorem diskEvidence (tree : Folders) (target : Gen) (folder : Folder)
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
      (limit : Size) (readerLimit : limit.val = vecLimit)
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
      (start finish : DiskBytes) (initialFiles : asItems start = final.bytes)
      (observations : fs.stored = asItems finish)
      (writes : ∀ a, replica.seal_trailer pairAdapter f pre body = ok a →
        replica.publish (diskPublisher pre body (Array.to_slice a) attempt
          (b.floor + 5*xs.length) (checkedStage pre.len body.len limit other))
          start d.five = ok (result,finish)) :
    (wire f (raw pre.val) (raw body.val)).length ≤ vecLimit ∧
    FolderEvidence tree target folder inner decode expected := by
  refine checkedEvidence tree target folder inner decode expected diff s os d kind writer
    lookup policy codec f pre body attempt other result named accepted checked limit readerLimit
    b prior old xs initial final items orig steps names loads fs observed budget reads ?_
  intro a enc
  obtain ⟨seq,published⟩ := publishSequence (writes a enc) accepted
  exact ⟨published,by rw [observations,(sequenceStore seq).1,initialFiles]⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
