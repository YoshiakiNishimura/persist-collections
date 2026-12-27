import ReplicaInventory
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

structure Sweep where
  old : DirKey
  active : DirKey
  before : StageFS
  actual : Option DirKey
  post : StageFS
  trace : Detach old active before actual post

def dropOld (s t : Backed diff) (event : Event) (sweep : Sweep) : Bool :=
  match event with
  | some (.Published,none) => canRelease s.world t.world sweep.old sweep.actual
  | _ => false

theorem dropSpec {s t : Backed diff} {event} {q : Request s.world}
    (hit : observed q event t.world) (c : Sweep) (drop : dropOld s t event c = true) :
    event = some (.Published,none) ∧ q.removed = true ∧ c.actual = some c.old ∧
    c.old ≠ c.active ∧ c.post.named = none ∧ c.post.dirs c.old = fun _ => none := by
  unfold dropOld at drop
  split at drop
  next eq =>
    obtain ⟨test,_,frame⟩ := releaseSpec hit c.trace
    obtain ⟨matched,_,gone⟩ := test.mp drop
    exact ⟨rfl,gone,matched,frame drop⟩
  next => contradiction

def advancePins (s : Inventory diff) (t : Backed diff) (step : ExtendsDisk s.current t)
    (event : Event) (c : Sweep) : Inventory diff where
  current := t
  extra := if dropOld s.current t event c then s.extra else s.all
  valid := by
    split
    · exact passPins s.valid step
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | h
      · exact ⟨step.1.agrees,step.2⟩
      · exact passPins s.valid step p h

structure Batch (s : Inventory diff) where
  input : Input s.current
  sweep : Event → Sweep
  changes : List Change
  cut : Nat

def BatchStep (s : Inventory diff) (b : Batch s) (event : Event) (u : Inventory diff) :=
  ∃ (t : Backed diff) (step : ExtendsDisk s.current t),
    observed b.input.toRequest event t.world ∧
    u = refresh (advancePins s t step event (b.sweep event)) b.changes b.cut

theorem batchTotal (s : Inventory diff) (b : Batch s) :
    ∃ event u, BatchStep s b event u ∧ SafeFrom s.current.world u.current.world ∧
      (∀ p ∈ s.extra, p ∈ u.extra) ∧
      (Sigma.mk diff s.current ∉ u.extra →
        event = some (.Published,none) ∧ b.input.removed = true ∧
        (b.sweep event).actual = some (b.sweep event).old) := by
  obtain ⟨event,t,hit,step,path⟩ := physicalStep s.current b.input
  let c := b.sweep event
  let u := refresh (advancePins s t step event c) b.changes b.cut
  refine ⟨event,u,⟨t,step,hit,rfl⟩,concatenate path .refl,?_,?_⟩
  · intro p hp
    change p ∈ (if dropOld s.current t event c then s.extra else s.all)
    split
    · exact hp
    · exact List.mem_cons_of_mem _ hp
  · intro gone
    have drop : dropOld s.current t event c = true := by
      by_contra no
      exact gone (by simp [u,refresh,advancePins,no,Inventory.all])
    obtain ⟨ok,removed,matched,_⟩ := dropSpec hit c drop
    exact ⟨ok,removed,matched⟩

abbrev Schedule (diff : Bool) := (s : Inventory diff) → Batch s

inductive Runs : Inventory diff → List (Schedule diff) → List (Event × Inventory diff) →
    Inventory diff → Prop where
  | nil (s) : Runs s [] [] s
  | cons {s u v event rest log} {act : Schedule diff}
      (step : BatchStep s (act s) event u) (tail : Runs u rest log v) :
      Runs s (act :: rest) ((event,u) :: log) v

def Follows (s u : Inventory diff) :=
  SafeFrom s.current.world u.current.world ∧ ∀ p ∈ s.extra, p ∈ u.extra

theorem followsTrans {s t u : Inventory diff} (first : Follows s t) (second : Follows t u) :
    Follows s u :=
  ⟨concatenate first.1.1 second.1.1,fun p hp => second.2 p (first.2 p hp)⟩

theorem batches (s : Inventory diff) (actions : List (Schedule diff)) :
    ∃ log v, Runs s actions log v ∧ log.length = actions.length ∧ Follows s v ∧
      ∀ event u, (event,u) ∈ log → Follows s u ∧ Follows u v := by
  induction actions generalizing s with
  | nil => exact ⟨[],s,.nil s,rfl,⟨repeatedCuts .refl,fun _ h => h⟩,by simp⟩
  | cons act rest ih =>
    obtain ⟨event,u,step,path,extra,_⟩ := batchTotal s (act s)
    have first : Follows s u := ⟨path,extra⟩
    obtain ⟨log,v,tail,len,final,all⟩ := ih u
    refine ⟨(event,u)::log,v,.cons step tail,by simp [len],followsTrans first final,?_⟩
    intro e z mem
    rcases List.mem_cons.mp mem with eq|later
    · cases eq; exact ⟨first,final⟩
    · obtain ⟨before,after⟩ := all e z later
      exact ⟨followsTrans first before,after⟩

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
