import ReplicaPrivateOpen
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

-- The OS may fail a required stat. Successful public probes must be accurate.
def FallibleDirent (p : ProbeInput) (row : RawEntry) :=
  p.1 = row.1 ∧ ∀ bs, p.1 = some bs → keepProbe p = true →
    ¬(bs = lockBytes ∨ bs.take 9 = privatePrefix) →
    ∀ dir, p.2 () = .ok dir → dir = row.2

def probeFailures (ps : List ProbeInput) :=
  ∃ p ∈ ps, keepProbe p = true ∧ ∃ code, (metadataProbe p.1 p.2).2 = .error code

theorem cleanProbes {ps rows} (paired : List.Forall₂ FallibleDirent ps rows)
    (clean : ¬ probeFailures ps) : List.Forall₂ MatchesDirent ps rows := by
  induction paired with
  | nil => exact .nil
  | @cons p row ps rows h _ ih =>
    refine .cons ⟨h.1,?_⟩ (ih ?_)
    · intro kept
      refine ⟨h.1,?_⟩
      intro bs named required
      have k : keepProbe p = true := by rw [keepProbe,h.1]; exact kept
      cases hit : p.2 () with
      | ok dir => rw [h.2 bs named k required dir hit]
      | error code =>
        exfalso
        apply clean
        refine ⟨p,by simp,k,code,?_⟩
        rw [named,probeError bs p.2 code required hit]
    · rintro ⟨x,mem,bad⟩
      exact clean ⟨x,List.mem_cons_of_mem _ mem,bad⟩

theorem failedProbes {ps} (failed : probeFailures ps) :
    probeScan ps = ok (.Err 0) := by
  obtain ⟨p,hp,k,code,bad⟩ := failed
  obtain ⟨front,rest,eq⟩ := List.append_of_mem (List.mem_filter.mpr ⟨hp,k⟩)
  rw [probeScan,decimalProducerEq,kernelEq,eq]
  exact probeRejected bad front rest

theorem fallibleOpen {s t : Damaged diff} {ops log bs} (run : UnifiedRun s ops log bs t)
    (start : Word) (pos : 0 < start.val) (prior : start.val ≤ s.recovered.round.head.val)
    (tails : List String) {rows after ps}
    (walk : DirectoryWalk (dirents t.recovered.generations tails) rows [])
    (changes : PrivateChanges rows after) (paired : List.Forall₂ FallibleDirent ps after) :
    ∃ minimum : Word, minimum.val = savedFloor start log ∧
      (probeFailures ps → ∀ reader, readSelected minimum (probeScan ps) reader = ok ([],none)) ∧
      ∀ slots other, (readSelected minimum (probeScan ps) (atHead t.recovered slots other) =
        ok ([roundGen diff t.recovered.round],some (raw (log.foldl advanceRead (readState s)).2.val))
        ↔ ¬ probeFailures ps) := by
  obtain ⟨m,eq,_,success⟩ := privateOpen run start pos prior
  have stop (h : probeFailures ps) (reader : ImageReader) :
      readSelected m (probeScan ps) reader = ok ([],none) := by
    simp [failedProbes h,readSelected,afterAcquire]
  refine ⟨m,eq,stop,?_⟩
  intro slots other
  constructor
  · intro hit fail
    rw [stop fail,Result.ok.injEq] at hit
    simp at hit
  · intro clean
    exact success tails rows after ps walk changes (cleanProbes paired clean) slots other

theorem rejectedProbe {ps : List ProbeInput} {p : ProbeInput}
    (mem : p ∈ ps) (kept : keepProbe p = true)
    (bad : classifyRaw (normalizeProbe p) = none)
    (minimum : Word) (reader : ImageReader) :
    readSelected minimum (probeScan ps) reader = ok ([],none) := by
  obtain ⟨left,right,eq⟩ := List.append_of_mem (List.mem_filter.mpr ⟨mem,kept⟩)
  have failed : probeScan ps = ok (.Err 0) := by
    rw [probeScan,decimalProducerEq,kernelEq,eq]
    change readDirectory _ = _
    rw [directoryResult,eventsStream,List.map_append,List.map_cons,streamReject bad]
    rfl
  simp [failed,readSelected,afterAcquire]

theorem publicNonDirectory {ps : List ProbeInput} {p : ProbeInput} {bs : Payload}
    (mem : p ∈ ps) (kept : keepProbe p = true) (named : p.1 = some bs)
    (publicName : ¬(bs = lockBytes ∨ bs.take 9 = privatePrefix))
    (wrong : p.2 () = .ok false) (minimum : Word) (reader : ImageReader) :
    readSelected minimum (probeScan ps) reader = ok ([],none) := by
  apply rejectedProbe mem kept _ minimum reader
  rw [probeValid p false wrong,named]
  simp [classifyRaw,not_or.mp publicName]

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
