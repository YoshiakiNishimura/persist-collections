import ReplicaNamedScan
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

def winning (old next : Gen) (p : MigrationCTL.Phase) (kept : Bool) :=
  if Replication.visible p kept then next else old

theorem cutWinner {n xs} {old next : Gen}
    (prior : Live n xs) (mem : old ∈ xs) (top : old.1.val = n) (fresh : next.1.val = n+1)
    (p : MigrationCTL.Phase) (kept removed : Bool)
    (uniform : ∀ y ∈ xs, y.2.1 = next.2.1) :
    let target := winning old next p kept
    let ys := cut xs next n p kept removed
    Live target.1.val ys ∧ target ∈ ys ∧ ∀ y ∈ ys, y.2.1 = target.2.1 := by
  intro target ys
  have number : target.1.val = (if Replication.visible p kept then n+1 else n) := by
    simp only [target,winning]; split <;> assumption
  refine ⟨number.symm ▸ atCut prior next fresh p kept removed,?_,?_⟩
  · simp only [target,ys,winning,cut]
    split
    · split
      · simp [fresh]
      · simp
    · exact mem
  · intro y hy
    have subset : y ∈ next :: xs := by
      unfold ys cut at hy
      split at hy
      · split at hy
        · exact (List.mem_filter.mp hy).1
        · exact hy
      · exact List.mem_cons_of_mem _ hy
    have policy : y.2.1 = next.2.1 := by
      rcases List.mem_cons.mp subset with rfl | h
      · rfl
      · exact uniform y h
    simp [target,winning,policy,uniform old mem,apply_ite Prod.snd,apply_ite Prod.fst]

variable {fs : Inodes} {d : Storage}

theorem namedCutCTL {c q w p last} (h : History c q (w,p,running) last)
    {n xs} {old next : Gen} (prior : Live n xs) (mem : old ∈ xs)
    (top : old.1.val = n) (fresh : next.1.val = n+1)
    (kept removed : Bool) (uniform : ∀ y ∈ xs, y.2.1 = next.2.1)
    {tails listing probes}
    (walk : DirectoryWalk (dirents (cut xs next n p kept removed) tails) listing [])
    (metadata : List.Forall₂ MatchesDirent probes listing)
    (attrs : Side → Payload) (decode : Data → Option Replication.Bundle)
    {l : LocalPlacement fs d} {live t diff s os rs}
    (policy : d.five = (winning old next p kept).2.1)
    (kind : (winning old next p kept).2.2 = (if diff then .diff else .log))
    (writer : Writer diff (winning old next p kept).1 s os)
    (writes : writeEdits d 0 os (entries s) = some rs)
    (installed : installedFrames l 0 os (entries s))
    (protect : ∀ n, n < (entries s).length → ∀ k ∈ l.ids n, live k)
    (run : PrivateRun live fs.stored t)
    (damage : PartKey → ReplicaSize.Row) (extra : Contents)
    (short : ∀ f ∈ extra, f.1.length ≤ 1)
    (f : PairDigest) (pre body : Buffer) (attempt : Nat → ReplicaSeal.Attempt)
    (other : replica.Barrier → Bool) (result : replica.Outcome)
    (rows : List ReplicaSize.Row) (inner : Payload → Option Manifest)
    (named : raw pre.val = ReplicaName.name (winning old next p kept))
    (configured : rows.length = (width d.five).val)
    (accepted : result ≠ .Rejected)
    (checkedPlan : inner (raw body.val) = some (fullPlan d.crc s os))
    {a} (enc : replica.seal_trailer pairAdapter f pre body = ok a)
    (pub : replica.publish (barriers other (fun i => completed (attempt i) pre body
      (Array.to_slice a))) () d.five = ok (result,()))
    (budget : 2 * faults (fun i => output (attempt i) pre body (Array.to_slice a)) 0 rows < rows.length)
    (codec : decode (raw s.current.val) = some (bundle w n attrs (chosen p kept))) :
    let target := winning old next p kept
    let side := chosen p kept
    let version := MigrationCTL.version w side
    let es := (probes.filter keepProbe).map normalizeProbe
    let m := inodeMedia (stagedLayout l t) (entries s).length damage
    replica.try_newest decimalProducer ⟨es,none,∅⟩ = ok (.Ok (some target)) ∧
    createPermitted es = ok false ∧
    ∃ (g : Replication.Group Manifest (fullPlan d.crc s os)) (v : Concrete g),
      g.envelope = wire f (ReplicaName.name target) (raw body.val) ∧
      g.decode = dec f (ReplicaName.name target) inner ∧ v.five = target.2.1 ∧
      ∀ ghost (otherReaders : Gen → Result (Option Data)),
      dispatch es (Function.update otherReaders target (readNamedFull (partFiles m.keys m.read ++ extra) ghost v
        target.1 (decide (target.2.2 = UnitKind.diff)) d)) = ok (some (raw s.current.val)) ∧
      decoded decode target.1.val version.number (some (raw s.current.val)) =
        some (attrs side,version) ∧ version.value.Valid ∧ Above version last ∧
      AG engine (w,p,recovered side) (guarantee engine last) := by
  intro target side version es m
  obtain ⟨current,member,policyAll⟩ := cutWinner prior mem top fresh p kept removed uniform
  obtain ⟨win,blocked,g,v,env,decoder,widthEq,read⟩ :=
    restartPrefix current member policyAll walk metadata policy kind writer writes installed
      protect run damage extra short f pre body attempt other result rows inner named
      configured accepted checkedPlan enc pub budget
  refine ⟨win,blocked,g,v,env,decoder,widthEq,?_⟩
  intro ghost otherReaders
  have good := StrategyWrites.bridge engine (erase h) side (Replication.allowed p kept)
  have media : MigrationCTL.decode (bundle w n attrs side).media = some version.value := good.2.1.1
  have number : (bundle w n attrs side).generation = target.1.val := by
    unfold target winning side chosen
    split <;> simp [bundle,top,fresh]
  refine ⟨read ghost (Function.update otherReaders target _) (by simp [Function.update,target,m]),?_,good.2.1.2.1,good.2.2.1,(restartSafety h kept).2⟩
  change decode (raw s.current.val) = some (bundle w n attrs side) at codec
  simp [decoded,codec,number,media]
  rfl

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
