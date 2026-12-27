import ReplicaRenameError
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

def diskReplies (pre body trailer : Buffer) (attempt : Nat → Attempt) (base : Nat)
    (other : replica.Barrier → Bool) (reply : replica.Reply) : replica.Perform DiskBytes where
  perform disk op := match op with
    | .Rename => ok (reply,disk)
    | .SyncParent => ok (if other .SyncParent then .Acknowledged else .Lost,disk)
    | .Slot i => do
      let (pass,next) ← slotAction pre body trailer (attempt i.val) (base+i.val) disk
      ok (if pass then .Acknowledged else .Rejected,next)
    | _ => ok (if other op then .Acknowledged else .Rejected,disk)

theorem latchedLostDisk {pre body trailer attempt base start five final} {other : replica.Barrier → Bool}
    (seq : DiskSequence pre body trailer attempt base start (width five).val final)
    (stage : other replica.Barrier.Stage = true) (sync : other replica.Barrier.SyncStage = true) :
    replica.publish (guarded (diskReplies pre body trailer attempt base other .Lost))
      ⟨start,.Clear⟩ five = ok (.Uncertain,⟨final,.Uncertain⟩) := by
  cases five
  · change DiskSequence _ _ _ _ _ _ 3 _ at seq
    cases seq with | write h e2 =>
     cases h with | write h e1 =>
      cases h with | write h e0 =>
       cases h
       rw [Nat.add_zero] at e0
       simp [replica.publish,replica.Latched.Insts.Persist_collections_proof_kernelReplicaPublication.run,
         diskReplies,e0,e1,e2,stage,sync]
  · change DiskSequence _ _ _ _ _ _ 5 _ at seq
    cases seq with | write h e4 =>
     cases h with | write h e3 =>
      cases h with | write h e2 =>
       cases h with | write h e1 =>
        cases h with | write h e0 =>
         cases h
         rw [Nat.add_zero] at e0
         simp [replica.publish,replica.Latched.Insts.Persist_collections_proof_kernelReplicaPublication.run,
           diskReplies,e0,e1,e2,e3,e4,stage,sync]

set_option maxHeartbeats 1400000 in
theorem lostDiskConditions {pre body trailer attempt base start five final}
    {other : replica.Barrier → Bool}
    (run : replica.publish (guarded (diskReplies pre body trailer attempt base other .Lost))
      ⟨start,.Clear⟩ five = ok (.Uncertain,⟨final,.Uncertain⟩)) :
    DiskSequence pre body trailer attempt base start (width five).val final ∧
      other .Stage = true ∧ other .SyncStage = true := by
  obtain ⟨b0,s0,e0⟩ := totalAction pre body trailer (attempt 0) (base+0) start
  obtain ⟨b1,s1,e1⟩ := totalAction pre body trailer (attempt 1) (base+1) s0
  obtain ⟨b2,s2,e2⟩ := totalAction pre body trailer (attempt 2) (base+2) s1
  obtain ⟨b3,s3,e3⟩ := totalAction pre body trailer (attempt 3) (base+3) s2
  obtain ⟨b4,s4,e4⟩ := totalAction pre body trailer (attempt 4) (base+4) s3
  rw [Nat.add_zero] at e0
  have stage : other .Stage = true := by
    by_contra no
    simp [replica.publish,replica.Latched.Insts.Persist_collections_proof_kernelReplicaPublication.run,
      diskReplies,no] at run
  refine ⟨?_,stage,?_⟩
  all_goals
    cases five <;> simp [replica.publish,
      replica.Latched.Insts.Persist_collections_proof_kernelReplicaPublication.run,
      diskReplies,stage,e0] at run
    all_goals
      cases b0 <;> simp [e1] at run
      cases b1 <;> simp [e2] at run
      cases b2 <;> simp at run
      try
        rw [e3] at run
        cases b3 <;> simp [e4] at run
        cases b4 <;> simp at run
      cases sync : other .SyncStage <;> simp [sync] at run
      first
      | rfl
      | subst_vars
        first
        | exact .write (.write (.write .empty e0) e1) e2
        | exact .write (.write (.write (.write (.write .empty e0) e1) e2) e3) e4

theorem latchRefines {pre body trailer attempt base start five final other} :
    replica.publish (guarded (diskReplies pre body trailer attempt base other .Lost))
      ⟨start,.Clear⟩ five = ok (.Uncertain,⟨final,.Uncertain⟩) ↔
    replica.publish (diskPublisher pre body trailer attempt base (renameAdapter other .lost))
      start five = ok (.Uncertain,final) := by
  rw [lostReplyIff]
  exact ⟨lostDiskConditions,fun ⟨seq,stage,sync⟩ => latchedLostDisk seq stage sync⟩

open ReplicaDecimal

theorem latchedRecovery {k start first xs s w c q last m n}
    (h : EncodedTrace k start first xs s w c q last m)
    (valid : start.Valid) (fits : start.Fits)
    (initial : Observation s.disk s.base s.current.2.1)
    (tails : List String) {listing : List RawEntry} (order : listing.Perm (baseline s.entries tails))
    {dest pre} (planned : planAfterOpen listing initial.rows s.digest .whole = ok (some (dest,pre)))
    {body trailer} (enc : replica.seal_trailer pairAdapter s.digest pre body = ok trailer)
    {attempt base limit other disk}
    (run : replica.publish (guarded (diskReplies pre body (Array.to_slice trailer) attempt base
      (checkedStage pre.len body.len limit other) .Lost)) ⟨s.disk,.Clear⟩ dest.2.1 =
        ok (.Uncertain,⟨disk,.Uncertain⟩))
    (encoded : k.encode ⟨s.number+1,n,w.dst.media⟩ = some body) (newId : Nat) (keep : Bool) :
    ∃ a : WholeRound s, a.disk = disk ∧ a.body = body ∧ a.advanced = keep ∧
      a.outcome = .Uncertain ∧ a.Checked ∧
      a.finish.number = start.number + (keep::xs).count true ∧ a.finish.Fits ∧
      Above (MigrationCTL.version w (if keep then .target else .source))
        (MigrationCTL.version first .source) ∧
      SafeOpen a.finish.entries a.finish.disk a.finish.base a.finish.current.2.1 a.finish.digest
        w (bootPhase .Uncertain) (if keep then .target else .source) last (selectedAttrs m n) k.decode := by
  let a : WholeRound s := ⟨initial,tails,listing,order,dest,pre,planned,body,trailer,enc,
    attempt,base,_,.Uncertain,disk,latchRefines.mp run,newId,none,by simp [parentChoices],false⟩
  have check : a.Checked := by
    refine ⟨limit,renameAdapter other .lost,?_⟩
    funext op
    cases op <;> rfl
  obtain ⟨_,advanced,rest⟩ := bothParentImages h valid fits a check rfl (n := n) encoded keep
  exact ⟨a.image rfl keep,rfl,rfl,advanced,rfl,check,rest⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
