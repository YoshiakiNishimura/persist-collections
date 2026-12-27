import ReplicaReplyProjection
import ReplicaLatchStep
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
open MigrationCTL.Phase

theorem diskPublishTotal (pre body trailer : Buffer) (attempt : Nat → Attempt) (base : Nat)
    (other : replica.Barrier → Bool) (start : DiskBytes) (five : Bool) :
    ∃ r disk, replica.publish (diskPublisher pre body trailer attempt base other)
      start five = ok (r,disk) := by
  obtain ⟨b0,s0,e0⟩ := totalAction pre body trailer (attempt 0) (base+0) start
  obtain ⟨b1,s1,e1⟩ := totalAction pre body trailer (attempt 1) (base+1) s0
  obtain ⟨b2,s2,e2⟩ := totalAction pre body trailer (attempt 2) (base+2) s1
  obtain ⟨b3,s3,e3⟩ := totalAction pre body trailer (attempt 3) (base+3) s2
  obtain ⟨b4,s4,e4⟩ := totalAction pre body trailer (attempt 4) (base+4) s3
  rw [Nat.add_zero] at e0
  cases five <;> simp [replica.publish,diskPublisher,e0,e1,e2,e3,e4]
  all_goals split_ifs <;> exact ⟨_,_,rfl⟩

theorem guardedPublishTotal (pre body trailer : Buffer) (attempt : Nat → Attempt) (base : Nat)
    (other : replica.Barrier → Bool) (reply : replica.Reply) (start : DiskBytes) (five : Bool) :
    ∃ r disk latch, replica.publish (guarded (diskReplies pre body trailer attempt base other reply))
      ⟨start,.Clear⟩ five = ok (r,⟨disk,latch⟩) := by
  obtain ⟨r,disk,eq⟩ := diskPublishTotal pre body trailer attempt base
    (renameAdapter other (replyModel reply)) start five
  have proj := replyProjection pre body trailer attempt base other reply start five
  rw [eq] at proj
  cases run : replica.publish (guarded (diskReplies pre body trailer attempt base other reply))
      ⟨start,.Clear⟩ five <;> rw [run] at proj
  · exact ⟨_,_,_,rfl⟩
  all_goals simp [forgetLatch] at proj

open ReplicaDecimal


theorem totalRead {k start first xs s w c q last m n}
    (h : EncodedTrace k start first xs s w c q last m)
    (valid : start.Valid) (fits : start.Fits)
    (initial : Observation s.disk s.base s.current.2.1)
    (tails : List String) {listing : List RawEntry} (order : listing.Perm (baseline s.entries tails))
    {dest pre} (planned : planAfterOpen listing initial.rows s.digest .whole = ok (some (dest,pre)))
    (body : Buffer) (attempt : Nat → Attempt) (base : Nat) (limit : Std.Usize)
    (other : replica.Barrier → Bool) (reply : replica.Reply) (newId : Nat) :
    ∃ trailer r disk latch, replica.seal_trailer pairAdapter s.digest pre body = ok trailer ∧
      replica.publish (guarded (diskReplies pre body (Array.to_slice trailer) attempt base
        (checkedStage pre.len body.len limit other) reply)) ⟨s.disk,.Clear⟩ dest.2.1 =
          ok (r,⟨disk,latch⟩) ∧
      parentChoices newId r ≠ [] ∧
      ∀ parent ∈ parentChoices newId r, ∀ (removed : Bool),
      (parent = some newId → k.encode ⟨s.number+1,n,w.dst.media⟩ = some body) →
    let keep := decide (parent = some newId)
    let side := chosen (bootPhase r) keep
    ∃ a : WholeRound s, a.disk = disk ∧ a.body = body ∧ a.advanced = keep ∧
      a.outcome = r ∧ a.Checked ∧ a.parent = parent ∧ a.removed = removed ∧
      a.finish.number = start.number + (keep::xs).count true ∧ a.finish.Fits ∧
      Above (MigrationCTL.version w side) (MigrationCTL.version first .source) ∧
      SafeOpen a.finish.entries a.finish.disk a.finish.base a.finish.current.2.1 a.finish.digest
        w (bootPhase r) side (publicationAck w last r) (selectedAttrs m n) k.decode := by
  obtain ⟨trailer,tr,_⟩ := trailerSpec (s.digest (raw pre.val) (raw body.val))
  have enc : replica.seal_trailer pairAdapter s.digest pre body = ok trailer := by
    simp only [replica.seal_trailer,pairAdapter,bind_ok,tr]
  obtain ⟨r,disk,latch,run⟩ := guardedPublishTotal pre body (Array.to_slice trailer) attempt
    base (checkedStage pre.len body.len limit other) reply s.disk dest.2.1
  refine ⟨trailer,r,disk,latch,enc,run,by cases r <;> simp [parentChoices],?_⟩
  intro parent seen removed encoded
  exact projectedRead h valid fits initial tails order planned enc run newId seen removed encoded

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
