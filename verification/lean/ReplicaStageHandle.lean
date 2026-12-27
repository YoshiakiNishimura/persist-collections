import ReplicaRelativeLink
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

abbrev DirKey := Nat × Nat
structure StageFS where
  named : Option DirKey
  dirs : DirKey → Children
  bytes : Nat → Item

def StageFS.view (s : StageFS) (fd : DirKey) : Staging := ⟨s.dirs fd,s.bytes⟩

def StageFS.put (s : StageFS) (fd : DirKey) (path : Nat) (value : Option Target) :=
  {s with dirs := Function.update s.dirs fd (Function.update (s.dirs fd) path value)}

inductive AtStage (live : Nat → Prop) (fd : DirKey) (start : StageFS) : StageFS → Prop where
  | pin (same : start.named = some fd) (empty : start.dirs fd = fun _ => none) : AtStage live fd start start
  | move {s} (run : AtStage live fd start s) (dest : Option DirKey) :
      AtStage live fd start {s with named := dest}
  | link {s path id} (run : AtStage live fd start s) (empty : s.dirs fd path = none) :
      AtStage live fd start (s.put fd path (some (.linked id)))
  | remove {s path} (run : AtStage live fd start s) :
      AtStage live fd start (s.put fd path none)
  | create {s path id} (run : AtStage live fd start s) (empty : s.dirs fd path = none)
      (fresh : ¬ live id) :
      AtStage live fd start {(s.put fd path (some (.created id))) with bytes := Function.update s.bytes id none}
  | write {s path id} (run : AtStage live fd start s) (held : s.dirs fd path = some (.created id))
      (v : Item) : AtStage live fd start {s with bytes := Function.update s.bytes id v}

theorem stageProjection {live fd start s} (run : AtStage live fd start s) :
    PrivateRun live start.bytes (s.view fd) ∧ ∀ other, other ≠ fd → s.dirs other = start.dirs other := by
  induction run with
  | pin _ empty => simp [StageFS.view,empty]; exact PrivateRun.start
  | move _ _ ih => exact ih
  | @link s path id _ empty ih =>
    refine ⟨?_,fun k hk => by simpa [StageFS.put,hk] using ih.2 k hk⟩
    simpa [StageFS.view,StageFS.put] using PrivateRun.link (id := id) (path := path) ih.1 empty
  | @remove s path _ ih =>
    refine ⟨?_,fun k hk => by simpa [StageFS.put,hk] using ih.2 k hk⟩
    simpa [StageFS.view,StageFS.put] using PrivateRun.remove (path := path) ih.1
  | @create s path id _ empty fresh ih =>
    refine ⟨?_,fun k hk => by simpa [StageFS.put,hk] using ih.2 k hk⟩
    simpa [StageFS.view,StageFS.put] using PrivateRun.create (path := path) ih.1 empty fresh
  | @write s path id _ held v ih =>
    exact ⟨PrivateRun.write (path := path) (id := id) ih.1 held v,ih.2⟩

def checkedStageSync (s : StageFS) (fd : DirKey) (synced : Bool) : Option Staging :=
  if synced && decide (s.named = some fd) then some (s.view fd) else none

theorem syncedStage {live fd start s synced stage} (run : AtStage live fd start s)
    (ok : checkedStageSync s fd synced = some stage) :
    synced = true ∧ s.named = some fd ∧ stage = s.view fd ∧
    ∀ id, live id → stage.bytes id = start.bytes id := by
  simp [checkedStageSync] at ok
  exact ⟨ok.1,ok.2.1,ok.2.2.symm,ok.2.2 ▸ (privateInvariant (stageProjection run).1).2⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
