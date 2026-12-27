import ReplicaStageRetry
import ReplicaIdentityChecks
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
theorem allocatedRecovery {s : WholeState} {w phase side last attrs decode}
    (head : s.Valid)
    (safe : SafeOpen s.entries s.disk s.base s.current.2.1 s.digest w phase side last attrs decode)
    {tails listing probes} (walk : DirectoryWalk (dirents s.entries tails) listing [])
    (metadata : List.Forall₂ MatchesDirent probes listing)
    (o : Observation s.disk s.base s.current.2.1)
    {before baseView : View} {files : Identity → Contents} (current : Identity → Contents) (x : StageSample)
    (scan : DirectoryWalk (listed (files (objectId x))) (sampled x) [])
    (noInsert : current (objectId x) ⊆ files (objectId x)) (data : List ReplicaSize.Row) {held named locked entry : StatId} {id : Identity}
    (path : before.path = some (key named))
    (lock : before.lockEntry (key held) = some (key entry))
    (checks : rootChecks held named locked entry = ok true)
    (fresh : Identity) (xs : List Attempt) (t : Payload)
    (handle : (acquire baseView (key held) fresh xs (fun _ => decide (x.check = ok true))).2 = some t)
    (stat : (reserve baseView (key held) fresh (HeldRoot.probes (xs.take 32))).generationDir
      (key held) (privateKey t) = some (x.namedDev.val,x.namedIno.val))
    (lookup : baseView.generationDir (key held) (ReplicaName.name s.current) = some id)
    (rows : (materialize baseView current s.current.2.1).slots id = o.rows) :
    let es := (probes.filter keepProbe).map normalizeProbe
    let v := MigrationCTL.version w side
    objectId x = fresh ∧ id ≠ fresh ∧
    checked before (stageWrite (materialize
      (reserve baseView (key held) fresh (HeldRoot.probes (xs.take 32))) current s.current.2.1) fresh data) (key held) (key locked) es s.digest decode v.number = ok (some (attrs side,v)) ∧
    v.value.Valid ∧ Above v last ∧ AG engine (w,phase,recovered side) (guarantee engine last) := by
  have success : allocate baseView (key held) (xs.take 32) = .created t ∧ x.check = ok true := by
    cases h : allocate baseView (key held) (xs.take 32) with
    | exhausted | failed => simp [acquire,h] at handle
    | created u =>
      by_cases pass : x.check = ok true
      · simp [acquire,h,pass] at handle
        exact ⟨by rw [handle],pass⟩
      · simp [acquire,h,pass] at handle
  have bound := (boundedBinding baseView (key held) fresh xs success.1).2.1
  have eq : objectId x = fresh :=
    ((stageSampleIff x).mp success.2).2.2.2.2.2.2.trans (Option.some.inj (stat.symm.trans bound))
  have pubLookup := (reservePublic baseView (key held) fresh (HeldRoot.probes (xs.take 32)) s.current).trans lookup
  have empty : realNames x.entries = [] := by
    have h := (stageSampleIff x).mp success.2
    simp [realNames,List.filter_eq_nil_iff,retainedName]
    grind
  have apart := distinctStage head o (vacantFromWalk scan current noInsert baseView s.current.2.1 empty) rows
  refine ⟨eq,eq ▸ apart,?_⟩
  have recover := verifiedRecovery head safe walk metadata o current x success.2 scan noInsert
    data path lock checks pubLookup rows
  rw [eq] at recover
  exact recover

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
