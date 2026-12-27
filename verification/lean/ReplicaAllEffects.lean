import ReplicaPartsOrder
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

theorem effectOutside {s path old fresh a frame t result}
    (effect : AttemptEffect s path old fresh a frame t result) {k} (ne : k ≠ fresh) :
    t.bytes k = s.bytes k := by
  unfold AttemptEffect at effect
  dsimp only at effect
  split at effect
  · rw [effect.1]; unfold attach; split <;> rfl
  · split at effect
    · obtain ⟨_,_,_,_,_,_,eq,_⟩ := effect
      rw [eq]
      simp [storePrefix,ne]
      unfold unbind attach
      split_ifs <;> rfl
    · rw [effect.1]
      unfold unbind attach
      split_ifs <;> rfl

variable {live : Nat → Prop}

theorem allSlotsSafe {plan i n s t code} (steps : OrderedSlots plan i n s t code)
    (fresh : ∀ j, ¬ live (plan.fresh j)) {k} (hk : live k) :
    t.bytes k = s.bytes k := by
  have ne : ∀ j, k ≠ plan.fresh j := fun j eq => fresh j (eq ▸ hk)
  induction steps with
  | done => rfl
  | stop effect _ => exact effectOutside effect (ne _)
  | more effect _ _ ih => exact ih.trans (effectOutside effect (ne _))

theorem allPartsSafe {a : PartPaths live} {d fresh p os n xs s t}
    (steps : PartSteps a d fresh p os n xs s t) {k} (hk : live k) :
    t.bytes k = s.bytes k := by
  induction steps with
  | nil => rfl
  | cons _ _ one _ ih => exact ih.trans (allSlotsSafe one (a.exclusive _) hk)

inductive StagingTrace (live : Nat → Prop) : Staging → Staging → Prop where
  | start {s} : StagingTrace live s s
  | parts {s t u} {a : PartPaths live} {d fresh p os n xs}
      (before : StagingTrace live s t)
      (steps : PartSteps a d fresh p os n xs t u) : StagingTrace live s u
  | slots {s t u} {a : PartPaths live} {d n frame i len code}
      (before : StagingTrace live s t)
      (steps : OrderedSlots (a.plan d n frame) i len t u code) : StagingTrace live s u
  | attempt {s t u path old fresh a frame result}
      (before : StagingTrace live s t) (exclusive : ¬ live fresh)
      (effect : AttemptEffect t path old fresh a frame u result) : StagingTrace live s u

theorem traceSafe {s t} (run : StagingTrace live s t) {k} (hk : live k) :
    t.bytes k = s.bytes k := by
  induction run with
  | start => rfl
  | parts _ steps ih => exact (allPartsSafe steps hk).trans ih
  | @slots _ _ a _ n _ _ _ _ _ steps ih =>
    exact (allSlotsSafe steps (a.exclusive n) hk).trans ih
  | attempt _ exclusive effect ih =>
    exact (effectOutside effect (fun eq => exclusive (eq ▸ hk))).trans ih

theorem traceInstall {initial s fs d n os es count} {l : Layout fs d}
    (run : StagingTrace (fun k => ∃ j < count, k ∈ l.ids j) (beginStage initial) s)
    (bound : n + es.length ≤ count) (disk : fs.stored = s.bytes) (source : AtRestart initial l n os es) :
    Installed l n os es := by
  apply intactInstall _ bound source
  rw [disk]
  exact fun _ hk => traceSafe run hk

theorem traceRestartCTL {c q w last}
    (h : History c q (w,MigrationCTL.Phase.pinned,running) last)
    {diff head s os rs} {d : Storage}
    (writer : Writer diff head s os) (run : writeEdits d 0 os (entries s) = some rs)
    {initial staging fs} {layout : Layout fs d}
    (trace : StagingTrace (fun k => ∃ j < (entries s).length, k ∈ layout.ids j)
      (beginStage initial) staging)
    (disk : fs.stored = staging.bytes) (sourceRows : AtRestart initial layout 0 os (entries s))
    (manifest : StagedPlan d.five (fullPlan d.crc s os))
    (attrs : Side → Data) (decode : Data → Option Replication.Bundle)
    (codec : decode (raw s.current.val) = some (Replication.bundle w head.val attrs .source)) :
    let v := MigrationCTL.version w .source
    (∃ (g : Replication.Group Manifest (fullPlan d.crc s os)) (vote : Concrete g),
      vote.five = d.five ∧ readFull vote head diff d = ok (some (raw s.current.val)) ∧
      decoded decode head.val v.number (some (raw s.current.val)) = some (attrs .source,v)) ∧
    v.value.Valid ∧ Above v last ∧
    AG engine (w,MigrationCTL.Phase.pinned,recovered .source) (guarantee engine last) := by
  intro v
  have installed := traceInstall trace (by simp) disk sourceRows
  obtain ⟨g,vote,width,read⟩ := inodeRestart writer run installed manifest
  have good := StrategyWrites.bridge engine (erase h) .source
    (Replication.allowed MigrationCTL.Phase.pinned false)
  have media : MigrationCTL.decode (Replication.bundle w head.val attrs .source).media =
      some v.value := good.2.1.1
  refine ⟨⟨g,vote,width,read,?_⟩,good.2.1.2.1,(restartSafety h false).1,(restartSafety h false).2⟩
  have number : (Replication.bundle w head.val attrs .source).generation = head.val := by
    simp [Replication.bundle]
  simp [decoded,codec,number,media]
  rfl

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
