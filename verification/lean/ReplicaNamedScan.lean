import ReplicaNamedPrefix
import ReplicaReopenCut
import ReplicaPinnedScan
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

theorem priorScan {xs : List Gen} {target : Gen}
    (prior : Live target.1.val xs) (mem : target ∈ xs)
    (uniform : ∀ y ∈ xs, y.2.1 = target.2.1)
    {tails listing probes} (walk : DirectoryWalk (dirents xs tails) listing [])
    (metadata : List.Forall₂ MatchesDirent probes listing) :
    let es := (probes.filter keepProbe).map normalizeProbe
    replica.try_newest decimalProducer ⟨es,none,∅⟩ = ok (.Ok (some target)) ∧
      createPermitted es = ok false := by
  intro es
  have order := (DirectoryWalk.complete.mp walk).filter (fun e => keepName e.1)
  rw [filterDirents] at order
  have eq : replica.try_newest decimalProducer ⟨es,none,∅⟩ =
      replica.try_newest decimalProducer ⟨listing.filter (fun e => keepName e.1),none,∅⟩ := by
    rw [decimalProducerEq,kernelEq]
    exact probeDirectory (filterProbes metadata)
  have win : replica.try_newest decimalProducer ⟨es,none,∅⟩ = ok (.Ok (some target)) := by
    rw [eq,decimalProducerEq,kernelOrder order,← decimalProducerEq]
    exact scanBaseline (.opened prior (newestAt prior target mem rfl)) uniform tails
  exact ⟨win,by simp [createPermitted,win]⟩

def dispatch (es : List RawEntry) (openGeneration : Gen → Result (Option Data)) :
    Result (Option Data) := do
  let winner ← replica.try_newest decimalProducer ⟨es,none,∅⟩
  match winner with
  | .Ok (some y) => openGeneration y
  | _ => ok none

variable {fs : Inodes} {d : Storage}

theorem restartPrefix {xs : List Gen} {target : Gen}
    (prior : Live target.1.val xs) (mem : target ∈ xs)
    (uniform : ∀ y ∈ xs, y.2.1 = target.2.1)
    {tails listing probes} (walk : DirectoryWalk (dirents xs tails) listing [])
    (metadata : List.Forall₂ MatchesDirent probes listing)
    {l : LocalPlacement fs d} {live t diff s os rs}
    (policy : d.five = target.2.1)
    (kind : target.2.2 = (if diff then .diff else .log))
    (writer : Writer diff target.1 s os)
    (writes : writeEdits d 0 os (entries s) = some rs)
    (installed : installedFrames l 0 os (entries s))
    (protect : ∀ n, n < (entries s).length → ∀ k ∈ l.ids n, live k)
    (run : PrivateRun live fs.stored t)
    (damage : PartKey → ReplicaSize.Row) (extra : Contents)
    (short : ∀ f ∈ extra, f.1.length ≤ 1)
    (f : PairDigest) (pre body : Buffer) (attempt : Nat → ReplicaSeal.Attempt)
    (other : replica.Barrier → Bool) (result : replica.Outcome)
    (rows : List ReplicaSize.Row) (inner : Payload → Option Manifest)
    (named : raw pre.val = ReplicaName.name target)
    (configured : rows.length = (width d.five).val)
    (accepted : result ≠ .Rejected)
    (checkedPlan : inner (raw body.val) = some (fullPlan d.crc s os))
    {a} (enc : replica.seal_trailer pairAdapter f pre body = ok a)
    (pub : replica.publish (barriers other (fun i => completed (attempt i) pre body
      (Array.to_slice a))) () d.five = ok (result,()))
    (budget : 2 * faults (fun i => output (attempt i) pre body (Array.to_slice a)) 0 rows < rows.length) :
    let es := (probes.filter keepProbe).map normalizeProbe
    let m := inodeMedia (stagedLayout l t) (entries s).length damage
    replica.try_newest decimalProducer ⟨es,none,∅⟩ = ok (.Ok (some target)) ∧
    createPermitted es = ok false ∧
    ∃ (g : Replication.Group Manifest (fullPlan d.crc s os)) (v : Concrete g),
      g.envelope = wire f (ReplicaName.name target) (raw body.val) ∧
      g.decode = dec f (ReplicaName.name target) inner ∧ v.five = target.2.1 ∧
      ∀ ghost openGeneration,
      openGeneration target = readNamedFull (partFiles m.keys m.read ++ extra) ghost v
        target.1 (decide (target.2.2 = UnitKind.diff)) d →
      dispatch es openGeneration = ok (some (raw s.current.val)) := by
  intro es m
  obtain ⟨win,blocked⟩ := priorScan prior mem uniform walk metadata
  obtain ⟨b,sealedEq,derive⟩ := commitGroup f pre body d.five attempt other result rows
    configured accepted inner checkedPlan
  rw [enc,Result.ok.injEq] at sealedEq
  subst b
  obtain ⟨_,g,v,_,_,env,decoder,wid,_⟩ := derive pub budget
  rw [named] at env decoder
  refine ⟨win,blocked,g,v,env,decoder,wid.trans policy,?_⟩
  intro ghost openGeneration bound
  have mode : decide (target.2.2 = UnitKind.diff) = diff := by rw [kind]; cases diff <;> simp
  rw [mode] at bound
  have still := prefixPlacement run (fun n _ h => protect n (by simpa using h)) installed
  have keep := retainedFrames (count := (entries s).length) (by simp) damage writes still
  have read := namedFullRecovery writer (fun _ _ => rfl) writes keep
    (imageOfInodes _ _ _ extra short) v ghost
  simp only [dispatch,es,win,bind_ok,bound]
  exact read

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
