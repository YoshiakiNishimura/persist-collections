import ReplicaRestage

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage ReplicaName ReplicaNamespace
open scoped Classical
noncomputable section
open ByteWrite (Events)
open ReplicaAdapter ReplicaPipeline
open Adaptive.TypedGraph
open ReplicationUnits (Data Edit Votes)
open ReplicationUnits (literal header)

theorem firstFailed {d : Storage} {i os es} (size : os.length = es.length)
    (failed : writeEdits d i os es = none) :
    ∃ j o e rs, os[j]? = some o ∧ es[j]? = some e ∧
      writeEdits d i (os.take j) (es.take j) = some rs ∧
      writeRecord d (i+j) o e.body = none := by
  induction es generalizing i os with
  | nil =>
    cases os <;> simp [writeEdits] at size failed
  | cons e es ih =>
    cases os with
    | nil => simp at size
    | cons o os =>
      cases run : writeRecord d i o e.body with
      | none => exact ⟨0,o,e,[],rfl,rfl,rfl,run⟩
      | some r =>
        have rest : writeEdits d (i+1) os es = none := by
          cases eq : writeEdits d (i+1) os es with
          | none => rfl
          | some => simp [writeEdits,run,eq] at failed
        obtain ⟨j,a,b,rs,orig,entry,prefixRun,bad⟩ := ih (by simpa using size) rest
        exact ⟨j+1,a,b,r::rs,orig,entry,by simp [writeEdits,run,prefixRun],
          by simpa [Nat.add_assoc,Nat.add_comm 1 j] using bad⟩

theorem payloadBound {a es} (h : Fits a es) (e : Edit) (mem : e ∈ es) :
    e.body.length ≤ vecLimit := by
  induction es generalizing a with
  | nil => simp at mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl|tail
    · have size := h.1
      simp only [ReplicationUnits.splice,List.length_append] at size
      omega
    exact ih h.2 tail

theorem writerFailure {diff head s os} {d : Storage} (writer : Writer diff head s os)
    (failed : writeEdits d 0 os (entries s) = none) :
    ∃ (i : Size) (o : Word) (e : Edit) (rs : List Part) (fit : e.body.length ≤ vecLimit),
      os[i.val]? = some o ∧ (entries s)[i.val]? = some e ∧
      writeEdits d 0 (os.take i.val) ((entries s).take i.val) = some rs ∧
      rs.length = i.val ∧
      ∃ j ∈ List.range (width d.five).val,
        emit (d.attempts i.val j) (asFrame o i e.body fit) = ok none := by
  obtain ⟨hist,size,_,fits⟩ := writerInvariant writer
  obtain ⟨j,o,e,rs,origin,entry,pre,bad⟩ := firstFailed size failed
  have lt := (List.getElem?_eq_some_iff.mp entry).choose
  have small := (timelineOk hist).1.1
  have bound : j < 2^UScalarTy.Usize.numBits := by
    have l : 33 < 2^UScalarTy.Usize.numBits := by scalar_tac
    split at small <;> omega
  have fit := payloadBound fits e (List.mem_of_getElem? entry)
  let i : Size := UScalar.ofNatCore j bound
  refine ⟨i,o,e,rs,fit,origin,entry,pre,?_,?_⟩
  · rw [(writeShape pre).1,List.length_take,Nat.min_eq_left lt.le]; rfl
  simp only [Nat.zero_add,writeRecord,dite_eq_left bound,dite_eq_left fit] at bad
  apply (slotFailure _ _ _).mp
  have exec := slotsSpec (unitSink (d.attempts j) (asFrame o i e.body fit))
    (fun k => acceptedSlot (d.attempts j k) (asFrame o i e.body fit))
    (unitSpec _ _) d.five
  change replica.emit_slots (unitSink (d.attempts j) (asFrame o i e.body fit)) () d.five = _
  rw [exec]
  unfold status
  split
  next h =>
    have yes := (slotSuccess (d.attempts j) (asFrame o i e.body fit) d.five).mpr (of_decide_eq_true h)
    rw [ite_eq_left yes] at bad
    contradiction
  next => rfl

open Adaptive.TypedGraph.AdaptiveReplication
open PersistCollections RepeatedRecoveryCTL RecoveryCTL.Mode
open MigrationCTL (Side engine)

def editStage (d : Storage) (os : List Word) (s : ChainImage)
    (other : replica.Barrier → Bool) : replica.Barrier → Bool :=
  match writeEdits d 0 os (entries s) with
  | none => stageResponse (core.result.Result.Err () : Status) other
  | some _ => stageResponse (core.result.Result.Ok () : Status) other

theorem failedUpdate {c q w last}
    (h : History c q (w,MigrationCTL.Phase.pinned,running) last)
    {diff head s os rs} {prior next : Storage}
    (writer : Writer diff head s os) (run : writeEdits prior 0 os (entries s) = some rs)
    (oldLive : SurvivingEdits prior 0 os (entries s))
    {g : Replication.Group Summary (summary prior.crc s)} (manifest : Concrete g)
    (attrs : Side → Data) (decode : Data → Option Replication.Bundle)
    (codec : decode (raw s.current.val) = some (Replication.bundle w head.val attrs .source))
    {fresh : Word} (inc : head.val < fresh.val) {b : Buffer} (limit : b.val.length ≤ vecLimit)
    {t} (advanceRun : advance diff s b = ok (some t))
    (failed : writeEdits next 0 (origins fresh (entries s) os (entries t)) (entries t) = none)
    (other : replica.Barrier → Bool) (slots : Nat → Bool) (kept : Bool) :
    let targets := origins fresh (entries s) os (entries t)
    let v := MigrationCTL.version w .source
    (∃ (i : Size) (o : Word) (e : Edit) (prefixRows : List Part) (fit : e.body.length ≤ vecLimit),
      targets[i.val]? = some o ∧ (entries t)[i.val]? = some e ∧
      writeEdits next 0 (targets.take i.val) ((entries t).take i.val) = some prefixRows ∧
      prefixRows.length = i.val ∧
      ∃ j ∈ List.range (width next.five).val,
        emit (next.attempts i.val j) (asFrame o i e.body fit) = ok none) ∧
    replica.publish (barriers (editStage next targets t other) slots) () next.five =
      ok (.Rejected,()) ∧
    Replication.chosen MigrationCTL.Phase.pinned kept = .source ∧
    (∃ out, readChain manifest head prior.five diff prior.crc rs = ok out ∧
      decoded decode head.val v.number out = some (attrs .source,v)) ∧
    v.value.Valid ∧ Above v last ∧
    AG engine (w,MigrationCTL.Phase.pinned,recovered .source) (guarantee engine last) := by
  intro targets v
  have newWriter := Writer.step writer fresh inc b limit advanceRun
  have good := StrategyWrites.bridge engine (erase h) .source
    (Replication.allowed MigrationCTL.Phase.pinned kept)
  obtain ⟨hist,_,files⟩ := chainSlots writer run oldLive
  have media : MigrationCTL.decode (Replication.bundle w head.val attrs .source).media =
      some v.value := good.2.1.1
  refine ⟨writerFailure newWriter failed,?_,rfl,⟨_,readTimeline hist (emittedParts files) manifest,?_⟩,
    good.2.1.2.1,(restartSafety h kept).1,(restartSafety h kept).2⟩
  · simp [targets,editStage,failed,replica.publish,barriers,stageResponse]
  · have number : (Replication.bundle w head.val attrs .source).generation = head.val := by simp [Replication.bundle]
    simp [decoded,codec,number,media]
    rfl

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
