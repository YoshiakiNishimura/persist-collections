import ReplicaTryNewest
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

abbrev RustEntry := core.result.Result (Option Gen) Nat

variable {S : Type} (ops : folding.Source S RustEntry)

/-- One observation per call, stopping on the first error without any premise on its successor. -/
inductive Pulls : S → List ScanEvent → Prop where
  | eof {s t} (next : ops.next_item s = ok (none,t)) : Pulls s []
  | error {s t code} (next : ops.next_item s = ok (some (.Err code),t)) :
      Pulls s [.error code]
  | step {s t event rest} (next : ops.next_item s = ok (some (.Ok event),t))
      (tail : Pulls t rest) : Pulls s (.ok event::rest)

/-- Counts the executed extracted loop bodies, including EOF or the failing pull. -/
inductive Runs : S → Option Gen → Nat → RustEntry → Prop where
  | stop {s best out} (done : replica.try_newest_loop.body ops s best =
      ok (ControlFlow.done out)) : Runs s best 1 out
  | more {s t best acc n out} (advance : replica.try_newest_loop.body ops s best =
      ok (ControlFlow.cont (t,acc))) (tail : Runs t acc n out) : Runs s best (n+1) out

def pullsNeeded : List ScanEvent → Nat
  | [] => 1
  | .error _ :: _ => 1
  | .ok _ :: rest => pullsNeeded rest + 1

theorem runsResult {s best n out} (run : Runs ops s best n out) :
    replica.try_newest_loop ops s best = ok out := by
  induction run with
  | stop done =>
    unfold replica.try_newest_loop
    rw [loop]
    simp [done]
  | more advance _ ih =>
    unfold replica.try_newest_loop
    rw [loop]
    simp only [advance,bind_ok]
    exact ih

theorem pullRuns {s es} (trace : Pulls ops s es) (best : Option Gen) :
    Runs ops s best (pullsNeeded es) (rustEvent (scanEvents best es)) := by
  induction trace generalizing best with
  | eof next =>
    apply Runs.stop
    simp [replica.try_newest_loop.body,next,scanEvents,rustEvent]
  | error next =>
    apply Runs.stop
    simp [replica.try_newest_loop.body,next,scanEvents,rustEvent]
  | @step s t event rest next _ ih =>
    cases event with
    | none =>
      exact .more (by simp [replica.try_newest_loop.body,next]) (ih best)
    | some g =>
      exact .more (by simp [replica.try_newest_loop.body,next,newestStep])
        (ih (ReplicaStorage.choose best g))

theorem runUnique {s best n out m other} (left : Runs ops s best n out)
    (right : Runs ops s best m other) : n = m ∧ out = other := by
  induction left generalizing m other with
  | stop done =>
    cases right with
    | stop eq => rw [done] at eq; simp_all
    | more eq _ => rw [done] at eq; simp at eq
  | more advance _ ih =>
    cases right with
    | stop eq => rw [advance] at eq; simp at eq
    | more eq tail =>
      rw [advance] at eq
      simp only [Result.ok.injEq,ControlFlow.cont.injEq,Prod.mk.injEq] at eq
      rcases eq with ⟨rfl,rfl⟩
      exact ⟨congrArg Nat.succ (ih tail).1,(ih tail).2⟩

theorem firstErrorCost {s code} (prior : List (Option Gen))
    (trace : Pulls ops s (prior.map Except.ok ++ [.error code])) :
    replica.try_newest ops s = ok (.Err code) ∧
    Runs ops s none (prior.length+1) (.Err code) := by
  have count : pullsNeeded (prior.map Except.ok ++ [.error code]) = prior.length+1 := by
    clear trace
    induction prior with
    | nil => rfl
    | cons x xs ih => simp [pullsNeeded,ih]
  have r := pullRuns ops trace none
  rw [count,show scanEvents none (prior.map Except.ok ++ [.error code]) = .error code
    from firstFailure prior code [] none] at r
  exact ⟨runsResult ops r,r⟩

theorem pullCTL {c q w last} (h : History c q (w,pinned,running) last)
    {live fd initial stageFS destination after syncStage renamed syncParent good}
    (steps : AtStage live fd initial stageFS)
    {n} {xs : List Gen} (prior : Live n xs) (x : Gen) (fresh : x.1.val = n+1)
    (items : List (Name (Bool × UnitKind)))
    (five : Bool) (policy : ∀ y ∈ xs, y.2.1 = five) (next : x.2.1 = five)
    (run : replica.publish (barriers
      (publishGates fd stageFS destination after syncStage renamed syncParent) good) () five =
      ok (.Uncertain,()))
    (attrs : Side → Payload) (decode : Data → Option Replication.Bundle)
    (inner : Payload → Option Manifest)
    {before : Folders} (listed : ListsTree (folderParts before) xs) (rows : Nat → ReplicaSize.Row)
    {actual : Folders}
    {es : List RawEntry} (scan : es.mapM classifyRaw = some items)
    (unique : (es.map Prod.fst).Nodup)
    (complete : ∀ y : Gen, ((some (name y),true) ∈ es ∧ y.1.val ≠ 0) ↔ actual y ≠ none)
    (outside : ∀ y, y ≠ x → actual y = before y)
    (atomic : actual x = none ∨ actual x = some ⟨stageFS.dirs fd,rows⟩)
    {cursor : S} (trace : Pulls ops cursor (classifiedEvents none [] es))
    (evidence :
      let kept := detected x (publicEntries items)
      let staged : Folder := ⟨stageFS.dirs fd,rows⟩
      let tree := actual
      let expected := bundle w n attrs (chosen switching kept)
      if Replication.visible switching kept then FolderEvidence tree x staged inner decode expected
      else ∀ old ∈ xs, old.1.val = n → ∀ dir, before old = some dir →
        FolderEvidence tree old dir inner decode expected) :
    let kept := detected x (publicEntries items)
    let side := chosen switching kept
    let v := MigrationCTL.version w side
    ∃ target, replica.try_newest ops cursor = ok (.Ok (some target)) ∧
      Runs ops cursor none (pullsNeeded (classifiedEvents none [] es)) (.Ok (some target)) ∧
      (∃ diff storage, ∃ (m : Manifest) (g : Replication.Group Manifest m) (vote : Concrete g)
        (data : Data), readFull vote target.1 diff storage = ok (some data) ∧
        decoded decode target.1.val v.number (some data) = some (attrs side,v)) ∧
      v.value.Valid ∧ Above v last ∧ AG engine (w,switching,recovered side) (guarantee engine last) := by
  obtain ⟨target,winner,safe⟩ := eventsCTL h steps prior x fresh items five policy next run
    attrs decode inner listed rows scan unique complete outside atomic evidence
  have r := pullRuns ops trace none
  rw [winner] at r
  exact ⟨target,runsResult ops r,r,safe⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
