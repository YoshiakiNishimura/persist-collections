import ReplicaHeldRoot
import ReplicaMetadata
import ReplicaLatchStep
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

-- Names are single directory components. Only successful mkdirat adds
-- a binding. Collision retries and aborted attempts leave old names alone.
def privateKey (tail : Payload) := privatePrefix ++ tail

def reserve (v : View) (root id : Identity) : List Payload → View
  | [] => v
  | tail :: rest =>
    if v.generationDir root (privateKey tail) = none then
      { v with generationDir := Function.update v.generationDir root (Function.update (v.generationDir root) (privateKey tail) (some id)) }
    else reserve v root id rest

theorem reserveFrame (v : View) (root id : Identity) (candidates : List Payload)
    (dir : Identity) (key : Payload)
    (safe : dir ≠ root ∨ v.generationDir dir key ≠ none ∨
      ∀ tail ∈ candidates, key ≠ privateKey tail) :
    (reserve v root id candidates).generationDir dir key = v.generationDir dir key := by
  induction candidates with
  | nil => rfl
  | cons x xs ih =>
    rw [reserve]
    split
    next fresh =>
      by_cases eq : dir = root
      · subst dir
        have apart : key ≠ privateKey x := by
          intro he
          subst key
          simp [fresh] at safe
        simp [Function.update,apart]
      · simp [Function.update,eq]
    next => exact ih (safe.imp_right (fun h => h.imp_right fun f t ht => f t (by simp [ht])))

theorem reservePublic (v : View) (root id : Identity) (candidates : List Payload) (g : Gen) :
    (reserve v root id candidates).generationDir root (ReplicaName.name g) =
      v.generationDir root (ReplicaName.name g) := by
  apply reserveFrame
  right; right
  intro tail _
  simp [ReplicaName.name,fixed,privateKey,privatePrefix]


theorem collisions (v : View) (root id : Identity) (candidates : List Payload)
    (busy : ∀ t ∈ candidates, v.generationDir root (privateKey t) ≠ none) :
    reserve v root id candidates = v := by
  induction candidates with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at busy
    rw [reserve,ite_eq_right busy.1,ih busy.2]

theorem reserveSlots (v : View) (root id : Identity) (candidates : List Payload) :
    (reserve v root id candidates).slots = v.slots := by
  induction candidates with
  | nil => rfl
  | cons x xs ih => rw [reserve]; split <;> first | rfl | exact ih

theorem stagedRecovery {s : WholeState} {w phase side last attrs decode}
    (head : s.Valid)
    (safe : SafeOpen s.entries s.disk s.base s.current.2.1 s.digest w phase side last attrs decode)
    {tails listing probes} (walk : DirectoryWalk (dirents s.entries tails) listing [])
    (metadata : List.Forall₂ MatchesDirent probes listing)
    (o : Observation s.disk s.base s.current.2.1)
    {before after : View} (fresh : Identity) (candidates : List Payload) {root guard id : Identity} (valid : verified before root guard)
    (lookup : after.generationDir root (ReplicaName.name s.current) = some id)
    (rows : after.slots id = o.rows) :
    let es := (probes.filter keepProbe).map normalizeProbe
    let v := MigrationCTL.version w side
    checked before (reserve after root fresh candidates) root guard es s.digest decode v.number = ok (some (attrs side,v)) ∧
    v.value.Valid ∧ Above v last ∧ AG engine (w,phase,recovered side) (guarantee engine last) := by
  apply recovery head safe walk metadata o valid (id := id)
  · rw [reservePublic,lookup]
  · rw [reserveSlots,rows]

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
