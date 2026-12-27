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
def readNamedPrior (files : Contents) (ghost : Nat → ReplicaVote.Slots) {m : Manifest} {g : Replication.Group Manifest m} (vote : Concrete g)
    (head : Word) (diff : Bool) (d : Storage) : Result (Option PriorImage) := do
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
        | some bs => do
          let bytes ← checkedFold d.crc hdr bs
          ok (bytes.bind (convertImage hdr bs))
      else ok none
    else ok none
theorem priorFromNames {diff head s os rs} {d : Storage} {m : PartMedia}
    (writer : Writer diff head s os)
    (trace : ∀ i j, m.attempt (i,j) = d.attempts i j)
    (run : writeEdits d 0 os (entries s) = some rs)
    (keep : retainedList m d.five 0 os (entries s))
    {files extra} (dir : DirectoryImage m files extra)
    {g : Replication.Group Manifest (fullPlan d.crc s os)} (v : Concrete g)
    (ghost : Nat → ReplicaVote.Slots) :
    ∃ prior, readNamedPrior files ghost v head diff d = ok (some prior) ∧
      headerValues prior.headers = (entries s).map header ∧
      bodyValues prior.blocks = (entries s).map Edit.body ∧
      prior.current = s.current ∧ retained prior = entries s := by
  obtain ⟨hist,attached,disk⟩ := storedWriter writer trace run keep
  have plan : observeParts d.observed 0 (fullPlan d.crc s os).parts = some rs :=
    observeWritten run
  have voted : loadManifest v ghost =
      ok (some (summary d.crc s,rs.map (replaceGhost ghost))) := by
    simp [loadManifest,ReplicaVote.readSpec,changeGhost d.observed ghost,plan,planSummary writer]
  obtain ⟨parts,same,_⟩ := namedGroups disk dir
  obtain ⟨_,_,_,read,_⟩ := partGroups parts
  have limit := (timelineOk hist).1.1
  have bound : (summary d.crc s).headers.length < 2^UScalarTy.Usize.numBits := by
    simp only [summary,List.length_map]
    have small : 33 < 2^UScalarTy.Usize.numBits := by scalar_tac
    split at limit <;> omega
  have count := timelineCount hist (UScalar.ofNatCore _ bound) (by simp [summary,UScalar.ofNatCore_val_eq])
  obtain ⟨xs,items,_⟩ := inputExists writer
  obtain ⟨hs,bs⟩ := decodeLists xs
  obtain ⟨headers,blocks⟩ := projections xs
  rw [items] at hs bs headers blocks
  have nonempty : inputBlocks xs ≠ [] := by
    intro empty
    simp [empty,bodyValues,entries] at blocks
  have size : (inputHeaders xs).length = (inputBlocks xs).length := by
    simp [inputHeaders,inputBlocks]
  refine ⟨⟨inputHeaders xs,inputBlocks xs,s.current⟩,?_,headers,blocks,rfl,?_⟩
  · simp only [readNamedPrior,voted,bind_ok,dite_eq_left bound,count,ite_true,ignoreGhost,
      same,read,foldTimeline hist,Option.bind_some]
    simp only [convertImage,summary,hs,bs,Option.bind_eq_bind,Option.bind_some,size,
      ne_eq,not_true_eq_false,nonempty,or_self,ite_false,blockInverse]
    rfl
  · simp only [retained,zipValues,headers,blocks,ReplicationUnits.combine]

theorem priorIndependent (files : Contents) (a b : Nat → ReplicaVote.Slots)
    {plan : Manifest} {g : Replication.Group Manifest plan} (v : Concrete g)
    (head : Word) (diff : Bool) (d : Storage) :
    readNamedPrior files a v head diff d = readNamedPrior files b v head diff d := by
  simp only [readNamedPrior,loadManifest,ReplicaVote.readSpec,bind_ok,Option.bind_some]
  rw [changeGhost a b]
  cases observeParts a 0 plan.parts <;> simp only [Option.map_none,Option.map_some,ignoreGhost]

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
