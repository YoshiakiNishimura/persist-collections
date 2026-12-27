import ReplicaFolderScan
import ReplicaNamedCut
import ReplicaFolder
import ReplicaNamedScan
import ReplicaNamedPrefix
import ReplicaReopenCut
import ReplicaPinnedScan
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

variable {fs : Inodes} {d : Storage}

def manifestFiles (folder : Folder) (five : Bool) : Contents :=
  (List.range (width five).val).map fun j => (slotBytes j,folder.manifest j)

theorem manifestShort (folder : Folder) (five : Bool) :
    ∀ f ∈ manifestFiles folder five, f.1.length ≤ 1 := by
  intro f hf
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hf
  simp [decimalSlot (List.mem_range.mp hj),digitName]

def folderResponse (folder : Folder) (path : Nat → Nat → Nat) (disk : Inodes)
    (damage : PartKey → ReplicaSize.Row) (k : PartKey) : ReplicaSize.Row :=
  match folder.parts (path k.1 k.2) with
  | none => (none,none)
  | some file => observedRows disk (fun _ => file.id) (fun _ => damage k) k.2

def resolvesHealthy (folder : Folder) (path : Nat → Nat → Nat)
    (l : LocalPlacement fs d) (count : Nat) :=
  ∀ i, i < count → ∀ j, j < (width d.five).val → inodeAt l i j ∉ fs.bad →
    ∃ file, folder.parts (path i j) = some file ∧ file.id = inodeAt l i j

def folderFiles (folder : Folder) (path : Nat → Nat → Nat) (disk : Inodes)
    (five : Bool) (count : Nat) (damage : PartKey → ReplicaSize.Row) :=
  partFiles ((List.range count).flatMap fun i =>
    (List.range (width five).val).map fun j => (i,j))
    (folderResponse folder path disk damage) ++ manifestFiles folder five

theorem folderProjection {folder path} {l : LocalPlacement fs d} {count}
    (bound : resolvesHealthy folder path l count) (damage : PartKey → ReplicaSize.Row) :
    let m := inodeMedia l count (folderResponse folder path fs damage)
    folderFiles folder path fs d.five count damage =
      partFiles m.keys m.read ++ manifestFiles folder d.five := by
  intro m
  unfold folderFiles partFiles
  congr 2
  apply List.map_congr_left
  intro k hk
  obtain ⟨i,hi,mem⟩ := List.mem_flatMap.mp hk
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
  by_cases bad : inodeAt l i j ∈ fs.bad
  · simp [m,inodeMedia,observedRows,bad]
  · obtain ⟨file,hit,idEq⟩ := bound i (List.mem_range.mp hi) j (List.mem_range.mp hj) bad
    simp [m,inodeMedia,observedRows,bad,folderResponse,hit,idEq]

def readFolder (tree : Folders) (es : List RawEntry)
    (path : Nat → Nat → Nat) (disk : Inodes) (damage : PartKey → ReplicaSize.Row)
    (ghost : Nat → ReplicaVote.Slots) {plan : Manifest} {g : Replication.Group Manifest plan}
    (v : Concrete g) (store : Storage) : Result (Option Data) := do
  let opened ← openScanned tree es
  match opened with
  | none => ok none
  | some (target,folder) =>
    readNamedFull (folderFiles folder path disk store.five plan.parts.length damage)
      ghost v target.1 (decide (target.2.2 = UnitKind.diff)) store

theorem folderReadCTL {c q w p last} (h : History c q (w,p,running) last)
    {n xs} {old next : Gen} (prior : Live n xs)
    (top : old.1.val = n) (fresh : next.1.val = n+1)
    (kept removed : Bool) (uniform : ∀ y ∈ xs, y.2.1 = next.2.1)
    {tails listing probes}
    {before : Folders} {previous stage : Folder}
    (bound : before old = some previous) (listed : ListsTree (folderParts before) xs)
    (walk : RootWalk (folderCut before next n stage p kept removed) tails listing)
    (metadata : List.Forall₂ MatchesDirent probes listing)
    (attrs : Side → Payload) (decode : Data → Option Replication.Bundle)
    {l : LocalPlacement fs d} {live t diff s os rs}
    (policy : d.five = (winning old next p kept).2.1)
    (kind : (winning old next p kept).2.2 = (if diff then .diff else .log))
    (writer : Writer diff (winning old next p kept).1 s os)
    (writes : writeEdits d 0 os (entries s) = some rs)
    (installed : installedFrames l 0 os (entries s))
    (protect : ∀ n, n < (entries s).length → ∀ k ∈ l.ids n, live k)
    (run : PrivateRun live fs.stored t)
    (damage : PartKey → ReplicaSize.Row) (path : Nat → Nat → Nat)
    (binding : resolvesHealthy (chosenFolder previous stage p kept) path l (entries s).length)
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
      ∀ ghost, readFolder tree es path (stagedInodes fs t) damage ghost v d =
        ok (some (raw s.current.val)) ∧
      decoded decode target.1.val version.number (some (raw s.current.val)) =
        some (attrs side,version) ∧ version.value.Valid ∧ Above version last ∧
      AG engine (w,p,recovered side) (guarantee engine last) := by
  intro target side version es tree folder
  have opened := scanCutFolder prior top fresh uniform bound listed walk metadata
  have mem := (listed old).mpr (by simp [folderParts,bound])
  obtain ⟨current,member,policyAll⟩ := cutWinner prior mem top fresh p kept removed uniform
  obtain ⟨win,blocked⟩ := priorScan current member policyAll (walkOfCut prior fresh listed walk) metadata
  have configured : (folder.rows d.five).length = (width d.five).val := by simp [Folder.rows]
  obtain ⟨b,sealEq,derive⟩ := commitGroup f pre body d.five attempt other result
    (folder.rows d.five) configured accepted inner checkedPlan
  rw [enc,Result.ok.injEq] at sealEq
  subst b
  obtain ⟨len,g,v,size,slots,env,decoder,wid,sz,io,actual,_⟩ :=
    derive pub (by rw [configured]; exact budget)
  rw [named] at env decoder
  refine ⟨opened,win,blocked,g,v,env,decoder,wid.trans policy,len,size,slots,sz,io,actual,?_⟩
  intro ghost
  have good := StrategyWrites.bridge engine (erase h) side (Replication.allowed p kept)
  have media : MigrationCTL.decode (bundle w n attrs side).media = some version.value := good.2.1.1
  have number : (bundle w n attrs side).generation = target.1.val := by
    unfold target winning side chosen
    split <;> simp [bundle,top,fresh]
  refine ⟨?_,?_,good.2.1.2.1,good.2.2.1,(restartSafety h kept).2⟩
  · have still := prefixPlacement run (fun n _ h => protect n (by simpa using h)) installed
    have keep := retainedFrames (count := (entries s).length) (by simp)
      (folderResponse folder path (stagedInodes fs t) damage) writes still
    have read := namedFullRecovery writer (fun _ _ => rfl) writes keep
      (imageOfInodes _ _ _ _ (manifestShort folder d.five)) v ghost
    have mode : decide (target.2.2 = UnitKind.diff) = diff := by
      unfold target; rw [kind]; cases diff <;> simp
    have count : (fullPlan d.crc s os).parts.length = (entries s).length := by
      simp [fullPlan,(writerInvariant writer).2.1]
    change openScanned tree es = ok (some (target,folder)) at opened
    have resolve : resolvesHealthy folder path (stagedLayout l t) (entries s).length := binding
    simp only [readFolder,opened,bind_ok,mode,count,folderProjection resolve]
    exact read
  · change decode (raw s.current.val) = some (bundle w n attrs side) at codec
    simp [decoded,codec,number,media]
    rfl

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
