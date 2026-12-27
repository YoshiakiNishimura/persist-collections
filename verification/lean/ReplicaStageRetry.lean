import ReplicaRejectLoop
import ReplicaStageAt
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
namespace HeldRoot

inductive Attempt where
  | error
  | probe (tail : Payload)

inductive Allocation where
  | exhausted
  | failed
  | created (tail : Payload)

def allocate (v : View) (root : Identity) : List Attempt → Allocation
  | [] => .exhausted
  | .error :: _ => .failed
  | .probe t :: rest =>
    if v.generationDir root (privateKey t) = none then .created t else allocate v root rest

def probes : List Attempt → List Payload
  | [] | .error :: _ => []
  | .probe t :: rest => t :: probes rest

def collision (v : View) (root : Identity) : Attempt → Prop
  | .error => False
  | .probe t => v.generationDir root (privateKey t) ≠ none

theorem firstFree (v : View) (root : Identity) (xs : List Attempt) (t : Payload) :
    allocate v root xs = .created t ↔
      v.generationDir root (privateKey t) = none ∧
      ∃ before after, xs = before ++ .probe t :: after ∧ ∀ a ∈ before, collision v root a := by
  induction xs with
  | nil => simp [allocate]
  | cons a xs ih =>
    constructor
    · cases a with
      | error => simp [allocate]
      | probe u =>
        rw [allocate]
        split
        next h =>
          intro eq
          cases eq
          exact ⟨h,[],xs,rfl,by simp⟩
        next h =>
          intro found
          obtain ⟨free,b,c,e,busy⟩ := ih.mp found
          exact ⟨free,.probe u :: b,c,by simp [e],by simp only [List.forall_mem_cons]; exact ⟨h,busy⟩⟩
    · rintro ⟨free, _ | ⟨b,bs⟩,c,e,busy⟩
      · simp at e
        simp [e.1,allocate,free]
      · simp at e
        obtain ⟨rfl,e⟩ := e
        have h := busy a (by simp)
        cases a with
        | error => exact False.elim h
        | probe u =>
          change v.generationDir root (privateKey u) ≠ none at h
          rw [allocate,ite_eq_right h]
          exact ih.mpr ⟨free,bs,c,e,fun d hd => busy d (by simp [hd])⟩

theorem exactReservation (v : View) (root id : Identity) (xs : List Attempt) :
    reserve v root id (probes xs) =
      match allocate v root xs with
      | .created t => { v with generationDir := Function.update v.generationDir root (Function.update (v.generationDir root) (privateKey t) (some id)) }
      | _ => v := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | error => rfl
    | probe t =>
      by_cases h : v.generationDir root (privateKey t) = none <;>
        simp [probes,reserve,allocate,h,ih]

theorem exhaustedIff (v : View) (root : Identity) (xs : List Attempt) :
    allocate v root xs = .exhausted ↔ ∀ a ∈ xs, collision v root a := by
  induction xs with
  | nil => simp [allocate]
  | cons a xs ih =>
    simp only [List.forall_mem_cons]
    cases a with
    | error => simp [allocate,collision]
    | probe t =>
      by_cases h : v.generationDir root (privateKey t) = none <;>
        simp [allocate,h,collision,ih]

theorem boundedBinding (v : View) (root id : Identity) (xs : List Attempt)
    {t} (created : allocate v root (xs.take 32) = .created t) :
    v.generationDir root (privateKey t) = none ∧
    (reserve v root id (probes (xs.take 32))).generationDir root (privateKey t) = some id ∧
    ∃ before after, before.length < 32 ∧ xs.take 32 = before ++ .probe t :: after ∧
      ∀ a ∈ before, collision v root a := by
  obtain ⟨free,b,c,e,h⟩ := (firstFree ..).mp created
  refine ⟨free,by simp [exactReservation,created,Function.update],b,c,?_,e,h⟩
  have len := congrArg List.length e
  simp at len
  omega

-- A pin or validation failure returns no handle, but does not undo mkdirat.
def acquire (v : View) (root id : Identity) (xs : List Attempt)
    (validate : Payload → Bool) : View × Option Payload :=
  (reserve v root id (probes (xs.take 32)),
    match allocate v root (xs.take 32) with
    | .created t => if validate t then some t else none
    | _ => none)

theorem orphanRetry (v : View) (root id : Identity) (xs : List Attempt)
    (validate : Payload → Bool) (s : String)
    (made : allocate v root (xs.take 32) = .created s.toByteArray.data.toList)
    (failed : validate s.toByteArray.data.toList = false)
    {es after : List RawEntry} (walk : DirectoryWalk (stagedDir s :: es) after []) :
    (acquire v root id xs validate).2 = none ∧
    ∃ k, (stagedDir s).1 = some k ∧ v.generationDir root k = none ∧
      (acquire v root id xs validate).1.generationDir root k = some id ∧
      createPermitted after = createPermitted es ∧
      replica.try_newest decimalProducer ⟨after,none,∅⟩ =
        replica.try_newest decimalProducer ⟨es,none,∅⟩ := by
  have changes : PrivateChanges es after :=
    .add (.same es) [s] (DirectoryWalk.complete.mp walk)
  obtain ⟨free,bound,_⟩ := boundedBinding v root id xs made
  exact ⟨by simp [acquire,made,failed],_,stageBytes s,free,bound,
    privateGuard changes,privateScan changes⟩

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
