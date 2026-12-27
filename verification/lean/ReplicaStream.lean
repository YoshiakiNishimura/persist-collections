import ReplicaRawNames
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

/-- Outer none is an error, some none is clean exhaustion without a generation. -/
def stream : Option Bool → List Word → Option Gen → List RawEntry → Option (Option Gen)
  | _,_,best,[] => some best
  | policy,seen,best,e::es =>
    match classifyRaw e with
    | none => none
    | some .lock | some .staging => stream policy seen best es
    | some (.generation g) =>
      if replica.classify false false true true
          (decide (policy = none ∨ policy = some g.2.1)) (decide (g.1 ∉ seen)) = ok .Admit
      then stream (some g.2.1) (g.1::seen) (ReplicaStorage.choose best g) es
      else none

theorem streamFold (es : List RawEntry) (policy : Option Bool) (seen : List Word)
    (best : Option Gen) :
    stream policy seen best es =
      (es.mapM classifyRaw).bind fun items =>
        if valid Prod.fst policy seen (publicEntries items)
        then some ((publicEntries items).foldl ReplicaStorage.choose best) else none := by
  induction es generalizing policy seen best with
  | nil => simp [stream,publicEntries,valid]
  | cons e es ih =>
    cases he : classifyRaw e with
    | none => simp [stream,he,List.mapM_cons]
    | some x =>
      cases x with
      | lock | staging =>
        rw [stream,he]
        cases rest : es.mapM classifyRaw <;>
          simp [List.mapM_cons,he,rest,ih,publicEntries]; split_ifs <;> simp_all
      | generation g =>
        rw [stream,he]
        by_cases p : policy = none ∨ policy = some g.2.1 <;>
          by_cases u : g.1 ∈ seen <;> cases rest : es.mapM classifyRaw <;>
          simp [List.mapM_cons,he,rest,ih,publicEntries,valid,replica.classify,p,u]

theorem streamInspect {es items} (scan : List.mapM classifyRaw es = some items)
    {target : Gen} (okScan : inspect Prod.fst none [] items = ok (some (publicEntries items)))
    (winner : replica.newest source (publicEntries items) = ok (some target)) :
    stream none [] none es = some (some target) := by
  rw [streamFold,scan,Option.bind_some]
  rw [ReplicaNamespace.scan] at okScan
  rw [ReplicaStorage.newest,Result.ok.injEq] at winner
  split <;> simp_all

theorem streamReject {e : RawEntry} (bad : classifyRaw e = none)
    (front suffix : List RawEntry) (policy seen best) :
    stream policy seen best (front ++ e::suffix) = none := by
  have fail : (front ++ e::suffix).mapM classifyRaw = none := by
    induction front with
    | nil => simp [List.mapM_cons,bad]
    | cons x xs ih => cases hx : classifyRaw x <;> simp [List.mapM_cons,hx,ih]
  rw [streamFold,fail]
  rfl

theorem streamCTL {c q w last} (h : History c q (w,pinned,running) last)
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
    ∃ target, stream none [] none es = some (some target) ∧
      (∃ diff storage, ∃ (m : Manifest) (g : Replication.Group Manifest m) (vote : Concrete g)
        (data : Data), readFull vote target.1 diff storage = ok (some data) ∧
        decoded decode target.1.val v.number (some data) = some (attrs side,v)) ∧
      v.value.Valid ∧ Above v last ∧ AG engine (w,switching,recovered side) (guarantee engine last) := by
  obtain ⟨_,_,inspectOK,target,_,winner,dir,_,_,diff,d,s,os,g,m,_,_,_,_,_,_,_,_,_,_,_,read,
    decodedOK,safety⟩ := rawNamesCTL h steps prior x fresh items five policy next run attrs decode
      inner listed rows scan unique complete outside atomic evidence
  exact ⟨target,streamInspect scan inspectOK winner,⟨diff,d,_,g,m,_,read,decodedOK⟩,safety⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
