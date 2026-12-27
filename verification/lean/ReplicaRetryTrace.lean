import ReplicaRejectedHistory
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
open MigrationCTL.Phase

-- All captures refer to cuts of a single trace, newest first.
abbrev Cuts := List (Lifetimes × DiskBytes)

inductive RetryTrace : Cuts → Lifetimes → DiskBytes → Prop where
  | initial (t d) : RetryTrace [(t,d)] t d
  | reject {cuts t d pre body trailer attempt base other five final}
      (prior : RetryTrace cuts t d)
      (run : replica.publish (diskPublisher pre body trailer attempt base other) d five =
        ok (.Rejected,final)) : RetryTrace ((t,final)::cuts) t final
  | delayed {cuts t d after} (prior : RetryTrace cuts t d) (late : LateWrites d d after) :
      RetryTrace ((t,after)::cuts) t after
  | unlink {cuts t d} (prior : RetryTrace cuts t d) (j : Nat) :
      RetryTrace ((Function.update t j (t j+1),Function.update d j none)::cuts)
        (Function.update t j (t j+1)) (Function.update d j none)

theorem captureCut {cuts t d} (trace : RetryTrace cuts t d)
    {u x k} (cut : (u,x) ∈ cuts) (live : x k ≠ none) : Held k (u k) t d := by
  induction trace with
  | initial =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp cut)
    exact .capture live rfl
  | reject prior run ih =>
    rcases List.mem_cons.mp cut with eq | old
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact .capture live rfl
    · exact .writes (ih old) (actualBarriers run).1
  | delayed prior late ih =>
    rcases List.mem_cons.mp cut with eq | old
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact .capture live rfl
    · exact .writes (ih old) (.delayed .start late)
  | unlink prior j ih =>
    rcases List.mem_cons.mp cut with eq | old
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact .capture live rfl
    · exact .unlink (ih old) j

inductive CutWrites (cuts : Cuts) (o : Objects) : Objects → Prop where
  | nil : CutWrites cuts o o
  | land {u x k p} (prior : CutWrites cuts o p)
      (cut : (u,x) ∈ cuts) (live : x k ≠ none) (bytes : ByteWrite.Bytes) :
      CutWrites cuts o (completeObject p k (u k) bytes)

theorem cutCompletions {cuts t start o p} (trace : RetryTrace cuts t start)
    (writes : CutWrites cuts o p) : Completions t start o p := by
  induction writes with
  | nil => exact .nil
  | land _ cut live bytes ih => exact .write ih (captureCut trace cut live) bytes

theorem interleaveCutWrites {cuts t d o p} (trace : RetryTrace cuts t d)
    (before : visibleObjects t o = d) (writes : CutWrites cuts o p) :
    RetryTrace ((t,visibleObjects t p)::cuts) t (visibleObjects t p) := by
  have late := projectCompletions (cutCompletions trace writes)
  rw [before] at late
  exact .delayed trace late

theorem interleavedDomain {cuts t d o p} (trace : RetryTrace cuts t d)
    (before : visibleObjects t o = d) (writes : CutWrites cuts o p) (k : Nat) :
    visibleObjects t p k = none ↔ d k = none := by
  have late := projectCompletions (cutCompletions trace writes)
  rw [before] at late
  constructor
  · intro empty
    by_contra used
    exact occupiedPersists (.delayed .start late) used empty
  · intro free
    exact (lateFrame late free).trans free
theorem interleavedAction {cuts t d o p} (trace : RetryTrace cuts t d)
    (before : visibleObjects t o = d) (writes : CutWrites cuts o p)
    (pre body trailer : Buffer) (a : Attempt) (k : Nat) {done final}
    (step : slotAction pre body trailer a k d = ok (done,final)) :
    ∃ after, slotAction pre body trailer a k (visibleObjects t p) = ok (done,after) := by
  rw [runAction] at step ⊢
  simp only [interleavedDomain trace before writes k]
  split_ifs at step ⊢ <;> simp_all


theorem retryTraceVote {pre body a attempt base start five disk f other r}
    (kind : UnitKind) (named : raw pre.val = ReplicaName.name (firstGen five kind))
    (enc : replica.seal_trailer pairAdapter f pre body = ok a)
    (run : replica.publish (diskPublisher pre body (Array.to_slice a) attempt base other) start five = ok (r,disk))
    (accepted : r ≠ .Rejected)
    {new} (binding : Option Nat → Option Nat) (tails : List String) {es : List RawEntry}
    (order : es.Perm (baseline ((firstNamespace (firstGen five kind) disk (decide (binding none = some new)) (acceptedPhase r)).map Prod.fst) tails))
    (fs : Inodes) (fault : Nat → ReplicaSize.Row)
    {t o p} (before : visibleObjects t o = disk) {cuts} (trace : RetryTrace cuts t start) (writes : CutWrites cuts o p)
    (ops : List LaterEdit) (away : ∀ op ∈ ops, awayFromStage base (width five).val op)
    (crash : ∀ k, binding k ∈ jointHistory (acceptedHistory t new r) ops k)
    (stable : prefixVisible (decide (binding none = some new)) (acceptedPhase r) = true → ∀ i, i < (width five).val → base+i ∉ fs.bad →
      (fs.stored (base+i)).map (fun v => v.val) = reopenObjects (fun k => binding (some k)) p (base+i))
    (budget : prefixVisible (decide (binding none = some new)) (acceptedPhase r) = true → 2 * localFaults fs base five < (width five).val) :
    let seen := prefixVisible (decide (binding none = some new)) (acceptedPhase r)
    createPermitted es = ok (!seen) ∧
    replica.try_newest decimalProducer ⟨es,none,∅⟩ =
      ok (.Ok (if seen then some (firstGen five kind) else none)) ∧
    (seen = true → EnvelopeRead five (manifestRows fs base five fault) f pre body) := by
  exact diskHistoryVote kind named enc run accepted binding tails order fs fault before
    (cutCompletions trace writes) ops away crash stable budget

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
