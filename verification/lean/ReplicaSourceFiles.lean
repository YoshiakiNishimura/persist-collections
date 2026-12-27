import ReplicaOccupied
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

theorem placedOccupied {initial trace frame i ids}
    (placed : Placed (saved initial) trace frame i ids)
    (success : ∀ j, i ≤ j → j < i + ids.length → acceptedSlot (trace j) frame = true) :
    ∀ k ∈ ids, initial k ≠ none := by
  induction ids generalizing i with
  | nil => simp
  | cons id ids ih =>
    rw [Placed] at placed
    simp only [List.length_cons] at success
    intro k hk
    rcases List.mem_cons.mp hk with eq | tail
    · subst k
      have first := placed.1
      rw [acceptedOutput _ _ (success i le_rfl (by omega)),Result.ok.injEq] at first
      intro absent
      simp [saved,absent] at first
    · exact ih placed.2 (fun j lo hi => success j (by omega) (by omega)) k tail

theorem sourceOccupied {initial fs d n os es rs} {l : Layout fs d}
    (source : AtRestart initial l n os es)
    (run : writeEdits d n os es = some rs) :
    ∀ j, n ≤ j → j < n+es.length → ∀ k ∈ l.ids j, initial k ≠ none := by
  induction es generalizing n os rs with
  | nil => intro j lo hi; simp at hi; omega
  | cons e es ih =>
    cases os with
    | nil => simp [AtRestart] at source
    | cons o os =>
      rw [AtRestart] at source
      rw [writeEdits] at run
      cases one : writeRecord d n o e.body <;> simp [one] at run
      cases tail : writeEdits d (n+1) os es <;> simp [tail] at run
      intro j lo hi
      simp only [List.length_cons] at hi
      by_cases eq : j = n
      · subst j
        unfold writeRecord at one
        split at one <;> try contradiction
        split at one <;> try contradiction
        dsimp only at one
        split at one <;> try contradiction
        rename_i hn hx slots
        apply placedOccupied (source.2.1 (UScalar.ofNatCore n hn) rfl hx)
        intro idx _ bound
        rw [l.size,Nat.zero_add] at bound
        exact (slotSuccess _ _ _).mp slots idx (List.mem_range.mpr bound)
      · exact ih source.2.2 tail j (by omega) (by omega)

theorem retainedInstall {initial staging fs d os es rs} {layout : Layout fs d}
    {pre body trailer attempt base other start five result final}
    (source : AtRestart initial layout 0 os es)
    (run : writeEdits d 0 os es = some rs)
    (trace : StagingTrace (fun k => ∃ j < es.length, k ∈ layout.ids j)
      (beginStage initial) staging)
    (startFiles : asItems start = staging.bytes)
    (publish : replica.publish (diskPublisher pre body trailer attempt base other)
      start five = ok (result,final))
    (stored : fs.stored = asItems final) : Installed layout 0 os es := by
  apply intactInstall _ (by simp : 0 + es.length ≤ es.length) source
  intro k hk
  obtain ⟨j,hi,mem⟩ := hk
  have same : asItems start k = initial k := by
    rw [startFiles]
    exact traceSafe trace (k := k) ⟨j,hi,mem⟩
  have occupied := sourceOccupied source run j (by omega) (by omega) k mem
  rw [stored,retainedFiles publish k (by rw [same]; exact occupied),same]

theorem rejectedRestartCTL {c q w last}
    (h : History c q (w,MigrationCTL.Phase.pinned,running) last)
    {diff head s os rs} {d : Storage}
    (writer : Writer diff head s os) (run : writeEdits d 0 os (entries s) = some rs)
    {initial staging fs} {layout : Layout fs d}
    (trace : StagingTrace (fun k => ∃ j < (entries s).length, k ∈ layout.ids j)
      (beginStage initial) staging)
    {pre body trailer attempt base other start five final}
    (startFiles : asItems start = staging.bytes)
    (publish : replica.publish (diskPublisher pre body trailer attempt base other)
      start five = ok (.Rejected,final))
    (stored : fs.stored = asItems final) (sourceRows : AtRestart initial layout 0 os (entries s))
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
  have installed := retainedInstall sourceRows run trace startFiles publish stored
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
