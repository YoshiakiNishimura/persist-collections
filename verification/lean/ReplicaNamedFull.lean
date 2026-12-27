import ReplicaNamedWriter
import ReplicaNamedChain
import ReplicaManifestCTL
import ReplicaNamedBudget
import ReplicaHistoryCTL
import ReplicaNamedRead
import ReplicaEmit
import ReplicaPartKeys
import ReplicaParts
import ReplicaDecimalSlots
import ReplicaManifestNames
import ReplicaBoundPin
import ReplicaStageRetry
import ReplicaIdentityChecks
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

def replaceGhost (slots : Nat → ReplicaVote.Slots) (r : Part) : Part :=
  { r with slots := slots r.index.val }

theorem changeGhost (a b : Nat → ReplicaVote.Slots) (i : Nat) (ds : List Descriptor) :
    observeParts b i ds = (observeParts a i ds).map (List.map (replaceGhost b)) := by
  induction ds generalizing i with
  | nil => rfl
  | cons x xs ih =>
    by_cases fits : i < 2^UScalarTy.Usize.numBits
    · rw [observeParts,observeParts,ih]
      simp only [typedSize,dite_eq_left fits]
      cases typedSize x.length <;> cases observeParts a (i+1) xs <;>
        simp [replaceGhost,UScalar.ofNatCore_val_eq]
    · have no : typedSize i = none := by rw [typedSize,dite_eq_right fits]
      simp [observeParts,no]

theorem ignoreGhost (files : Contents) (head : Word) (five : Bool) (crc : Checksum)
    (rs : List Part) (b : Nat → ReplicaVote.Slots) :
    namedParts files head five crc (rs.map (replaceGhost b)) =
      namedParts files head five crc rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons,namedParts,namedParts,ih]
    rfl

def readNamedFull (files : Contents) (ghost : Nat → ReplicaVote.Slots) {m : Manifest} {g : Replication.Group Manifest m} (vote : Concrete g)
    (head : Word) (diff : Bool) (d : Storage) : Result (Option Data) := do
  let info ← loadManifest vote ghost
  match info with
  | none => ok none
  | some (hdr,rs) =>
    if h : hdr.headers.length < 2^UScalarTy.Usize.numBits then do
      let valid ← replica.replay_count (UScalar.ofNatCore hdr.headers.length h) diff
      if valid then do
        let blocks ← namedParts files head d.five d.crc rs
        match blocks with
        | none => ok none
        | some bs => checkedFold d.crc hdr bs
      else ok none
    else ok none

theorem namedFullRecovery {diff head s os rs} {d : Storage} {m : PartMedia}
    (writer : Writer diff head s os)
    (trace : ∀ i j, m.attempt (i,j) = d.attempts i j)
    (run : writeEdits d 0 os (entries s) = some rs)
    (keep : retainedList m d.five 0 os (entries s))
    {files extra} (dir : DirectoryImage m files extra)
    {g : Replication.Group Manifest (fullPlan d.crc s os)} (v : Concrete g)
    (ghost : Nat → ReplicaVote.Slots) :
    readNamedFull files ghost v head diff d = ok (some (raw s.current.val)) := by
  obtain ⟨hist,attached,disk⟩ := storedWriter writer trace run keep
  have plan : observeParts d.observed 0 (fullPlan d.crc s os).parts = some rs :=
    observeWritten run
  have voted : loadManifest v ghost =
      ok (some (summary d.crc s,rs.map (replaceGhost ghost))) := by
    simp [loadManifest,ReplicaVote.readSpec,changeGhost d.observed ghost,plan,planSummary writer]
  have recovered := namedTimeline hist disk dir (summaryVote v (planSummary writer d.crc))
  rw [← recovered]
  simp only [readNamedFull,voted,bind_ok,ignoreGhost,namedChain,ReplicaVote.readSpec]
  rfl

theorem independentRead (files : Contents) (a b : Nat → ReplicaVote.Slots)
    {plan : Manifest} {g : Replication.Group Manifest plan} (v : Concrete g)
    (head : Word) (diff : Bool) (d : Storage) :
    readNamedFull files a v head diff d = readNamedFull files b v head diff d := by
  simp only [readNamedFull,loadManifest,ReplicaVote.readSpec,bind_ok,Option.bind_some]
  rw [changeGhost a b]
  cases observeParts a 0 plan.parts <;> simp only [Option.map_none,Option.map_some,ignoreGhost]

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
