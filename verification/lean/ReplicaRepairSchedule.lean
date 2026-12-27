import ReplicaRepairUnique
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

abbrev RepairPolicy (d : Bool) :=
  (w : World d) → List (Event × Nat) → Request w

inductive RepairPath : World diff → List (Event × Nat) → List (RepairPolicy diff) →
    List (Event × World diff) → World diff → Prop where
  | nil {w prior} : RepairPath w prior [] [] w
  | cons {w prior p ps e u log v} :
      WorldObservation w (p w prior) (worldBufferBound w) e u →
      RepairPath u (prior ++ [(e,u.round.head.val)]) ps log v →
      RepairPath w prior (p::ps) ((e,u)::log) v

def repliesOf (log : List (Event × World diff)) :=
  log.map (fun x => (x.1,x.2.round.head.val))

theorem pathReceipts {w v : World diff} {prior ps log}
    (run : RepairPath w prior ps log v) :
    log.length = ps.length ∧ Receipts w.round.head.val (repliesOf log) v.round.head.val := by
  induction run with
  | nil => exact ⟨rfl,.nil⟩
  | cons obs _ ih => exact ⟨by simp [ih.1],.cons (worldReplySpec obs) ih.2⟩

theorem scheduleWitness (w : World diff) (prior : List (Event × Nat))
    (ps : List (RepairPolicy diff)) :
    ∃ log v, RepairPath w prior ps log v ∧ MonotoneRead w v ∧
      readsImage v w.round.bytes ∧
      ∀ e u, (e,u) ∈ log → MonotoneRead w u ∧ readsImage u w.round.bytes ∧
        AG (machine diff) (point u) (guarantee (machine diff) (version w)) := by
  induction ps generalizing w prior with
  | nil => exact ⟨[],w,.nil,⟨le_rfl,RepeatedRecoveryCTL.same _⟩,imageOf _,by simp⟩
  | cons p ps ih =>
    obtain ⟨e,u,obs,reading,mon,ctl⟩ := worldRepair w (p w prior)
    obtain ⟨log,v,path,tail,last,all⟩ := ih u (prior ++ [(e,u.round.head.val)])
    have eq := readUnique reading
    refine ⟨_,v,.cons obs path,mon.trans tail,by rw [eq]; exact last,?_⟩
    intro f z mem
    rcases List.mem_cons.mp mem with hit | later
    · cases hit; exact ⟨mon,reading,ctl⟩
    · obtain ⟨step,bytes,_⟩ := all f z later
      exact ⟨mon.trans step,by rw [eq]; exact bytes,(mon.trans step).ctl⟩

theorem scheduleFromDamage (s : Damaged diff) (last : Nat)
    (floor : last ≤ s.recovered.round.head.val) (ps : List (RepairPolicy diff)) :
    ∃ log v, RepairPath s.recovered [] ps log v ∧ log.length = ps.length ∧
      last ≤ (repliesOf log).foldl recordAck last ∧
      (repliesOf log).foldl recordAck last ≤ v.round.head.val ∧
      readsImage v s.origin.world.round.bytes ∧
      AG (machine diff) (point v) (guarantee (machine diff) (version s.recovered)) ∧
      ∀ e u, (e,u) ∈ log → readsImage u s.origin.world.round.bytes ∧
        AG (machine diff) (point u) (guarantee (machine diff) (version s.recovered)) := by
  obtain ⟨log,v,run,mon,reading,all⟩ := scheduleWitness s.recovered [] ps
  obtain ⟨len,rs⟩ := pathReceipts run
  obtain ⟨low,high,_⟩ := ledgerBounds rs last floor
  rw [← (recoverySpec s).2.2.2.2.2.2.1]
  exact ⟨log,v,run,len,low,high,reading,mon.ctl,fun e u h => (all e u h).2⟩

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
