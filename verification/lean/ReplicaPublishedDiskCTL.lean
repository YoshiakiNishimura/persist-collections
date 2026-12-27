import ReplicaDiskCallbacks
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
open MigrationCTL.Phase

theorem publishedDiskCTL {c q w last} (h : History c q (w,cleanup,running) last)
    {n xs g} (hist : CacheHistory n xs g false)
    (x : Gen) (alloc : cachedNext g false = some x.1)
    {retired active staged t} (ret : Retirement retired active staged t) (removed : Bool)
    (policy : ∀ y ∈ xs, y.2.1 = x.2.1)
    (extras : List String) {es : List RawEntry}
    (order : es.Perm (extras.map stagedDir ++ baseline (retainedGenerations xs x n removed) []))
    (attrs : Side → Payload) (decode : Data → Option Replication.Bundle)
    (inner : Payload → Option Manifest)
    {before : Folders} (listed : ListsTree (folderParts before) xs)
    (diff : Bool) (s : ChainImage) (os : List Word) (d : Storage)
      (kind : x.2.2 = if diff then .diff else .log)
      (writer : Writer diff x.1 s os)
      (widthEq : d.five = x.2.1)
      (codec : decode (raw s.current.val) = some (bundle w n attrs (chosen cleanup true)))
      (f : PairDigest) (pre body : Buffer) (attempt : Nat → Attempt)
      (other : replica.Barrier → Bool)
      (named : raw pre.val = ReplicaName.name x)
      (checked : inner (raw body.val) = some (fullPlan d.crc s os))
      (limit : Size) (readerLimit : limit.val = vecLimit)
      {live : Nat → Prop} (b : Blocks live d.five) (prior : PriorImage)
      (old : List Word) (xs : List DiskEdit) (initial : Nat → Item) (final : Staging)
      (items : xs.map toEdit = entries s) (orig : originsAt x.1 prior old 0 xs = os)
      (steps : PartSteps b.toPartPaths d x.1 prior old 0 xs (beginStage initial) final)
      (names : final.names = staged.dirs active)
      (loads : InitialReads (d := d) b initial x.1 prior old 0 xs)
      (fs : Inodes)
      (observed : ∀ j, j < xs.length →
        (d.observed j).val = publicSlots d fs b (fun _ => some (staged.dirs active)) x j)
      (budget : 2 * fs.bad.length < (width d.five).val)
      (fault : Nat → ReplicaSize.Row)
      (start finish : DiskBytes) (initialFiles : asItems start = final.bytes)
      (observations : fs.stored = asItems finish)
      (stageBytesEq : staged.bytes = asItems finish)
      (a : Array Std.U8 4#usize) (enc : replica.seal_trailer pairAdapter f pre body = ok a)
      (run :
        replica.publish (diskPublisher pre body (Array.to_slice a) attempt
          (b.floor + 5*xs.length) (checkedStage pre.len body.len limit other))
          start d.five = ok (.Published,finish)) :

    let rows := observedRows fs (fun i => b.floor + 5*xs.length + i) fault
    let side := chosen cleanup true
    let v := MigrationCTL.version w side
    (wire f (raw pre.val) (raw body.val)).length ≤ vecLimit ∧ t.bytes = fs.stored ∧ t.view active = staged.view active ∧
    replica.try_newest decimalProducer ⟨es,none,∅⟩ = ok (.Ok (some x)) ∧
    (∃ (diff : Bool) (d : Storage) (chain : ChainImage) (os : List Word)
      (group : Replication.Group Manifest (fullPlan d.crc chain os)) (vote : Concrete group)
      (len : Word) (size : Size) (slots : Slots) (f : PairDigest),
      x.2.2 = (if diff then .diff else .log) ∧
      vote.five = x.2.1 ∧ group.decode = dec f (ReplicaName.name x) inner ∧
      len.val = size.val ∧ slots.val = ((activeFolder t active rows).rows x.2.1).map (ReplicaSize.gated len) ∧
      vote.slots = exactSlots size slots ∧
      ReplicaVote.read vote = ok (some (fullPlan d.crc chain os)) ∧
      readFull vote x.1 diff d = ok (some (raw chain.current.val)) ∧
      decoded decode x.1.val v.number (some (raw chain.current.val)) = some (attrs side,v)) ∧
    v.value.Valid ∧ Above v last ∧ AG engine (w,cleanup,recovered side) (guarantee engine last) := by

  let rows := observedRows fs (fun i => b.floor + 5*xs.length + i) fault
  let tree := Function.update before x (some (activeFolder staged active rows))
  have lookup : tree x = some (activeFolder staged active rows) := by simp [tree]
  have writes : ∀ z, replica.seal_trailer pairAdapter f pre body = ok z →
      replica.publish (diskPublisher pre body (Array.to_slice z) attempt
        (b.floor + 5*xs.length) (checkedStage pre.len body.len limit other))
        start d.five = ok (.Published,finish) := by
    intro z hz
    rw [enc,Result.ok.injEq] at hz
    exact hz ▸ run
  obtain ⟨fit,ev⟩ := diskRows tree x (staged.dirs active) inner decode _ diff s os d kind writer
    widthEq codec f pre body attempt other .Published named (by simp) checked limit readerLimit
    b prior old xs initial final items orig steps names loads fs (by
      intro j hj
      simpa [publicSlots,folderParts,lookup,activeFolder] using observed j hj)
    budget fault lookup start finish initialFiles observations writes
  obtain ⟨tag,cb,_⟩ := diskCallbacks run (by simp) g x
  rw [widthEq] at cb
  have unchanged : t.bytes = staged.bytes := congrArg Staging.bytes (retireFrame ret)
  exact ⟨fit,unchanged.trans (stageBytesEq.trans observations.symm),(retireRecoveryCTL h hist x alloc cb ret removed policy extras order attrs
    decode inner listed rows ev).2⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
