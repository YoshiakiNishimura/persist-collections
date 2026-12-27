import ReplicaLatchedDisk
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

def replyModel : replica.Reply → RenameReply
  | .Lost => .lost
  | .Rejected => .preflight
  | .Acknowledged => .acknowledged

def forgetLatch (run : Result (replica.Outcome × replica.Latched DiskBytes)) := do
  let (r,t) ← run
  ok (r,t.inner)

set_option maxHeartbeats 2000000 in
theorem replyProjection (pre body trailer : Buffer) (attempt : Nat → Attempt) (base : Nat)
    (other : replica.Barrier → Bool) (reply : replica.Reply) (start : DiskBytes) (five : Bool) :
    forgetLatch (replica.publish (guarded (diskReplies pre body trailer attempt base other reply))
      ⟨start,.Clear⟩ five) =
    replica.publish (diskPublisher pre body trailer attempt base
      (renameAdapter other (replyModel reply))) start five := by
  obtain ⟨b0,s0,e0⟩ := totalAction pre body trailer (attempt 0) (base+0) start
  obtain ⟨b1,s1,e1⟩ := totalAction pre body trailer (attempt 1) (base+1) s0
  obtain ⟨b2,s2,e2⟩ := totalAction pre body trailer (attempt 2) (base+2) s1
  obtain ⟨b3,s3,e3⟩ := totalAction pre body trailer (attempt 3) (base+3) s2
  obtain ⟨b4,s4,e4⟩ := totalAction pre body trailer (attempt 4) (base+4) s3
  rw [Nat.add_zero] at e0
  cases st : other .Stage <;> simp [forgetLatch,replica.publish,
    replica.Latched.Insts.Persist_collections_proof_kernelReplicaPublication.run,
    diskReplies,diskPublisher,renameAdapter,st,e0,e1,e2,e3,e4]
  cases b0 <;> simp [e1]
  cases b1 <;> simp [e2]
  cases b2 <;> simp
  cases five <;> simp
  · cases sy : other .SyncStage <;> simp
    cases reply <;> cases par : other .SyncParent <;> cases rt : other .Retire <;>
      simp [replyModel]
  · rw [e3]
    cases b3 <;> simp [e4]
    cases b4 <;> simp
    cases sy : other .SyncStage <;> simp
    cases reply <;> cases par : other .SyncParent <;> cases rt : other .Retire <;>
      simp [replyModel]

open ReplicaDecimal

theorem projectedRead {k start first xs s w c q last m n}
    (h : EncodedTrace k start first xs s w c q last m)
    (valid : start.Valid) (fits : start.Fits)
    (initial : Observation s.disk s.base s.current.2.1)
    (tails : List String) {listing : List RawEntry} (order : listing.Perm (baseline s.entries tails))
    {dest pre} (planned : planAfterOpen listing initial.rows s.digest .whole = ok (some (dest,pre)))
    {body trailer} (enc : replica.seal_trailer pairAdapter s.digest pre body = ok trailer)
    {attempt base limit other reply disk r latch}
    (run : replica.publish (guarded (diskReplies pre body (Array.to_slice trailer) attempt base
      (checkedStage pre.len body.len limit other) reply)) ⟨s.disk,.Clear⟩ dest.2.1 =
        ok (r,⟨disk,latch⟩))
    (newId : Nat) {parent} (seen : parent ∈ parentChoices newId r) (removed : Bool)
    (encoded : parent = some newId → k.encode ⟨s.number+1,n,w.dst.media⟩ = some body) :
    let keep := decide (parent = some newId)
    let side := chosen (bootPhase r) keep
    ∃ a : WholeRound s, a.disk = disk ∧ a.body = body ∧ a.advanced = keep ∧
      a.outcome = r ∧ a.Checked ∧ a.parent = parent ∧ a.removed = removed ∧
      a.finish.number = start.number + (keep::xs).count true ∧ a.finish.Fits ∧
      Above (MigrationCTL.version w side) (MigrationCTL.version first .source) ∧
      SafeOpen a.finish.entries a.finish.disk a.finish.base a.finish.current.2.1 a.finish.digest
        w (bootPhase r) side (publicationAck w last r) (selectedAttrs m n) k.decode := by
  have model := replyProjection pre body (Array.to_slice trailer) attempt base
    (checkedStage pre.len body.len limit other) reply s.disk dest.2.1
  rw [run] at model
  simp [forgetLatch] at model
  let a : WholeRound s := ⟨initial,tails,listing,order,dest,pre,planned,body,trailer,enc,
    attempt,base,_,r,disk,model.symm,newId,parent,seen,removed⟩
  have check : a.Checked := by
    refine ⟨limit,renameAdapter other (replyModel reply),?_⟩
    funext op
    cases op <;> rfl
  refine ⟨a,rfl,rfl,rfl,rfl,check,rfl,rfl,?_⟩
  exact h.read valid fits a check (n := n) (fun yes => encoded (of_decide_eq_true yes))

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
