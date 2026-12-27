import ReplicaPrefix
namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage
open Adaptive.TypedGraph
open ReplicationUnits (Edit Data literal header)
open Planner.Folding (source)
open scoped Classical
noncomputable section
open ReplicaAdapter ReplicaPipeline ReplicaName ReplicaNamespace
open Adaptive.TypedGraph.AdaptiveReplication
open PersistCollections RepeatedRecoveryCTL RecoveryCTL.Mode
open MigrationCTL (Side engine)

def FailedPosition (d : Storage) (fresh : Word) (p : PriorImage) (os : List Word)
    (xs : List DiskEdit) (out : List Part) : Prop :=
  ∃ pre x post, xs = pre ++ x::post ∧ out.length = pre.length ∧
    PrefixRows d fresh p os 0 pre out ∧
    ∃ (i : Size) (_ : i.val = out.length) (hx : (toEdit x).body.length ≤ vecLimit),
      ∃ j ∈ List.range (width d.five).val,
        emit (d.attempts out.length j)
          (asFrame (guardedOrigin p os fresh out.length x) i (toEdit x).body hx) = ok none

theorem failurePosition {diff head t targets} (w : Writer diff head t targets)
    {d fresh p os xs out} (items : xs.map toEdit = entries t)
    (failed : replica.emit_edits source (editSink (guardedStep d fresh p os)) xs [] =
      ok (.Err (),out)) : FailedPosition d fresh p os xs out := by
  obtain ⟨pre,x,post,rows,split,eq,done,size,_,stop⟩ := stoppedAt d fresh p os [] xs failed
  simp only [List.nil_append] at eq
  subst rows
  simp only [List.length_nil, Nat.zero_add] at size
  obtain ⟨hist,_,_,fits⟩ := writerInvariant w
  have fit := payloadBound fits (toEdit x) (by rw [← items,split]; simp)
  have small := (timelineOk hist).1.1
  have len : (entries t).length = pre.length + (post.length + 1) := by
    rw [← items,split]; simp
  have bound : out.length < 2^UScalarTy.Usize.numBits := by
    have l : 33 < 2^UScalarTy.Usize.numBits := by scalar_tac
    split at small <;> omega
  exact ⟨pre,x,post,split,size,done,UScalar.ofNatCore out.length bound,rfl,fit,
    (slotFailure _ _ _).mp (stop bound fit)⟩

theorem guardedFailureCTL {c q w last}
    (h : History c q (w,MigrationCTL.Phase.pinned,running) last)
    {diff head s os rs} {prior next : Storage}
    (writer : Writer diff head s os) (run : writeEdits prior 0 os (entries s) = some rs)
    (oldLive : SurvivingEdits prior 0 os (entries s))
    {g : Replication.Group Summary (summary prior.crc s)} (manifest : Concrete g)
    (attrs : Side → Data) (decode : Data → Option Replication.Bundle)
    (codec : decode (raw s.current.val) = some (Replication.bundle w head.val attrs .source))
    {fresh : Word} (inc : head.val < fresh.val) {b : Buffer} (limit : b.val.length ≤ vecLimit)
    (other : replica.Barrier → Bool) (slots : Nat → Bool) (kept : Bool) :
    ∃ p t xs, readPrior manifest head prior rs = ok (some p) ∧
      advance diff s b = ok (some t) ∧
      typedStage diff p.headers p.blocks p.current b = ok (some xs) ∧
      let targets := origins fresh (entries s) os (entries t)
      let v := MigrationCTL.version w .source
      ∀ out, replica.emit_edits source
        (editSink (guardedStep next fresh p (rs.map Part.origin))) xs [] = ok (.Err (),out) →
        FailedPosition next fresh p (rs.map Part.origin) xs out ∧
        replica.publish (barriers (editStage next targets t other) slots) () next.five =
          ok (.Rejected,()) ∧
        Replication.chosen MigrationCTL.Phase.pinned kept = .source ∧
        (∃ data, readChain manifest head prior.five diff prior.crc rs = ok data ∧
          decoded decode head.val v.number data = some (attrs .source,v)) ∧
        v.value.Valid ∧ Above v last ∧
        AG engine (w,MigrationCTL.Phase.pinned,recovered .source) (guarantee engine last) := by
  obtain ⟨p,read,headers,blocks,current⟩ := readPriorSpec writer run oldLive manifest
  obtain ⟨t,xs,adv,stage,items⟩ := writerSource writer p.headers p.blocks b headers blocks
  refine ⟨p,t,xs,read,adv,by rw [current,stage],?_⟩
  intro targets v out err
  have previous : retained p = entries s := by
    rw [retained,zipValues,headers,blocks,ReplicationUnits.combine]
  have step := Writer.step writer fresh inc b limit adv
  refine ⟨failurePosition step items err,?_⟩
  rw [guardedStepSpec,previous,(writeShape run).2,emitEdits,
    positionSequence next fresh (entries s) os (writerInvariant writer).2.1.symm
      xs [] targets (by simp [targets,items]),← emitEdits] at err
  obtain ⟨result,exec,eq⟩ := loopBridge step next xs items
  rw [err,Result.ok.injEq] at exec
  subst result
  have failed : writeEdits next 0 targets (entries t) = none := eq.symm
  exact (failedUpdate h writer run oldLive manifest attrs decode codec inc limit adv
    failed other slots kept).2

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
