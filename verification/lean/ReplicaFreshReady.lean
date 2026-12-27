import ReplicaFreshStage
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

namespace Reopened
variable {diff : Bool}

theorem freshReady (mode : Bool) (next : NamedRound) (p : PriorImage)
    (positive : 0 < next.head.val) (limit : next.bytes.val.length ≤ vecLimit)
    (policy : next.vote.five = next.store.five)
    {encode : Manifest → Option Buffer} {device : replica.Barrier → Bool}
    (inner : Payload → Option Manifest)
    (codec : ∀ m (buf : Buffer), encode m = some buf → inner (raw buf.val) = some m)
    (gate : literalGate next.store next.head p next.bytes encode device = true)
    (decoded : inner (raw ((encodedRows encode next.store next.bytes next.head p []
      [typedLiteral next.bytes]).getD next.bytes).val) = some next.plan)
    {live : Nat → Prop} {b : Blocks live next.store.five} {start final fs folder}
    (steps : PartSteps b.toPartPaths next.store next.head p [] 0 [typedLiteral next.bytes] start final)
    (stored : Inodes.stored fs = final.bytes)
    (unlinked : ∀ j, j < (width next.store.five).val → (next.store.attempts 0 j).linked = false)
    (names : final.names = Folder.parts folder)
    (budget : 2 * ((blockRow next.store.five final.names b.name 0).map fs.mark).count true <
        (width next.store.five).val)
    (damage : PartKey → ReplicaSize.Row)
    (filesEq : next.files = folderFiles folder b.name fs next.store.five 1 damage) :
    Ready mode next := by
  obtain ⟨_,rows,_,emitted,_⟩ := (literalGateIff next.head next.head (fun _ => ok ())
    next.bytes next.store p encode device).mp gate
  have run := (freshLiteral next.head next.head positive (fun _ => ok ())
    next.bytes limit next.store rows mode).mp emitted
  unfold literalGate at gate
  obtain ⟨buf,enc,checked⟩ := acceptedEncoding inner codec gate
  rw [enc,Option.getD_some,checked,Option.some.injEq] at decoded
  have reads : InitialReads (d := next.store) b start.bytes next.head p [] 0
      [typedLiteral next.bytes] := by
    refine ⟨?_,trivial⟩
    intro hn hx j hj linked
    rw [unlinked j hj] at linked
    contradiction
  obtain ⟨l,installed,binding,_⟩ := deriveBindings steps stored reads (by simp)
    (by intro i hi; have : i = 0 := by simpa using hi
        subst i; exact budget) names
  have items : [typedLiteral next.bytes].map toEdit = entries (single next.bytes) := rfl
  rw [items] at installed
  simp only [originsAt,noOldOrigin] at installed decoded
  have retainedRows := retainedFrames (count := 1) (by simp [entries,single])
    (folderResponse folder b.name fs damage) run installed
  change next.files = folderFiles folder b.name fs next.store.five [typedLiteral next.bytes].length damage at filesEq
  rw [folderProjection binding] at filesEq
  refine ⟨single next.bytes,[next.head],rows,_,manifestFiles folder next.store.five,
    Writer.start next.head positive next.bytes limit,rfl,?_,policy,
    fun _ _ => rfl,run,retainedRows,?_⟩
  · rw [← decoded,writtenPlan,items,fullPlan]; rfl
  · rw [filesEq]
    exact imageOfInodes _ _ _ _ (manifestShort _ _)

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
