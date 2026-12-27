import ReplicaAssembly
namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage
open Adaptive.TypedGraph
open ReplicationUnits (Edit Data literal header)
open Planner.Folding (source)
open scoped Classical
noncomputable section
open ReplicaAdapter ReplicaPipeline ReplicaName ReplicaNamespace

variable {live : Nat → Prop} {d : Storage}

theorem stepsSequence {a : PartPaths live} {fresh p os n xs s u}
    (steps : PartSteps a d fresh p os n xs s u) (seen : List Part) (count : seen.length = n) :
    ∃ rows, sequenceEdits (guardedStep d fresh p os) seen xs = (.Ok (),rows) ∧
      rows.length = n + xs.length := by
  induction steps generalizing seen with
  | nil => exact ⟨seen,rfl,count⟩
  | @cons n x xs s t u hn hx one rest ih =>
    have slots := (slotSuccess (d.attempts n) (partFrame fresh p os n x hn hx) d.five).mpr
      (fun j hj => orderedAccepted one rfl (j := j) (by omega) (by simpa using hj))
    unfold partFrame at slots
    rw [sequenceEdits]
    simp only [guardedStep,count,writeRecord,dite_eq_left hn,dite_eq_left hx,ite_eq_left slots]
    obtain ⟨rows,eq,size⟩ := ih (seen ++ [record (guardedOrigin p os fresh n x)
      (UScalar.ofNatCore n hn) (asBlock (toEdit x).body hx) d.crc (d.observed n)])
      (by simp [count])
    exact ⟨rows,eq,by simp at size ⊢; omega⟩

theorem stepsEmit {a : PartPaths live} {fresh p os xs s u}
    (steps : PartSteps a d fresh p os 0 xs s u) :
    ∃ rows, replica.emit_edits source (editSink (guardedStep d fresh p os)) xs [] =
      ok (.Ok (),rows) ∧ rows.length = xs.length := by
  obtain ⟨rows,eq,size⟩ := stepsSequence steps [] rfl
  exact ⟨rows,by rw [emitEdits,eq],by simpa using size⟩

theorem decodedRestart {diff head image os rs} {old : Storage}
    (writer : Writer diff head image os)
    (run : writeEdits old 0 os (entries image) = some rs)
    (survive : SurvivingEdits old 0 os (entries image))
    {group : Replication.Group Summary (summary old.crc image)} (manifest : Concrete group)
    (fresh : Word) (inc : head.val < fresh.val) (next : Buffer)
    (limit : next.val.length ≤ vecLimit) :
    ∃ p t xs, readPrior manifest head old rs = ok (some p) ∧
      advance diff image next = ok (some t) ∧
      typedStage diff p.headers p.blocks p.current next = ok (some xs) ∧
      let targets := origins fresh (entries image) os (entries t)
      ∀ (b : Blocks live d.five) s u fs,
        PartSteps b.toPartPaths d fresh p (rs.map Part.origin) 0 xs s u →
        Inodes.stored fs = u.bytes →
        InitialReads (d := d) b s.bytes fresh p (rs.map Part.origin) 0 xs →
        (∀ j, j < xs.length → (d.observed j).val = resolveParts (d := d) fs b u j) →
        2 * fs.bad.length < (width d.five).val →
        StagedPlan d.five (fullPlan d.crc t targets) →
        (∃ rows, replica.emit_edits source
          (editSink (guardedStep d fresh p (rs.map Part.origin))) xs [] =
          ok (.Ok (),rows) ∧ rows.length = xs.length ∧ rows.length ≤ 33) ∧
        ∃ (g : Replication.Group Manifest (fullPlan d.crc t targets)) (v : Concrete g),
          v.five = d.five ∧ readFull v fresh diff d = ok (some (raw t.current.val)) := by
  obtain ⟨p,read,headers,blocks,current⟩ := readPriorSpec writer run survive manifest
  obtain ⟨t,xs,adv,stage,items⟩ := writerSource writer p.headers p.blocks next headers blocks
  refine ⟨p,t,xs,read,adv,by rw [current,stage],?_⟩
  intro targets b s u fs steps stored reads observed budget pub
  have previous : retained p = entries image := by
    rw [retained,zipValues,headers,blocks,ReplicationUnits.combine]
  obtain ⟨rows,exec,count⟩ := stepsEmit steps
  have small := (timelineOk (writerInvariant (Writer.step writer fresh inc next limit adv)).1).1.1
  have len := congrArg List.length items
  rw [List.length_map] at len
  refine ⟨⟨rows,exec,count,by split at small <;> omega⟩,?_⟩
  rw [(writeShape run).2] at steps reads exec
  exact assembledRestart writer previous inc limit adv items exec steps stored reads observed budget pub

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
