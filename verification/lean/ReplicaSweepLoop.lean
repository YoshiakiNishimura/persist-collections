import ReplicaIdentityChecks
import ReplicaRetireRecovery
import ReplicaStatKernel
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
open MigrationCTL.Phase
namespace HeldRoot

inductive SweepEvent where
  | readError
  | rebind (named : Option DirKey)
  | child (bytes : Buffer) (reply : replica.Reply)

-- Lost represents an unlink which took effect before the error.
def sweepLoop (fd : DirKey) (path : Payload → Nat) (s : StageFS) :
    List SweepEvent → Result (Bool × StageFS)
  | [] => ok (true,s)
  | .readError :: _ => ok (false,s)
  | .rebind named :: rest => sweepLoop fd path {s with named} rest
  | .child bytes reply :: rest => do
    let skip ← replica.navigation_entry bytes
    if skip then sweepLoop fd path s rest
    else
      let t := s.put fd (path (raw bytes.val)) none
      match reply with
      | .Rejected => ok (false,s)
      | .Lost => ok (false,t)
      | .Acknowledged => sweepLoop fd path t rest

theorem sweepTotal {fd initial s} (prior : PinnedSweep fd initial s)
    (path : Payload → Nat) (events : List SweepEvent) :
    ∃ done t, sweepLoop fd path s events = ok (done,t) ∧ PinnedSweep fd initial t := by
  induction events generalizing s with
  | nil => exact ⟨true,s,rfl,prior⟩
  | cons e rest ih =>
    cases e with
    | readError => exact ⟨false,s,rfl,prior⟩
    | rebind named => exact ih (.rebind prior named)
    | child bytes reply =>
      rw [sweepLoop,navigationMatch]
      simp only [bind_ok]
      split
      · exact ih prior
      · have step := PinnedSweep.unlink prior (path (raw bytes.val))
        cases reply with
        | Acknowledged => exact ih step
        | Lost => exact ⟨false,_,rfl,step⟩
        | Rejected => exact ⟨false,s,rfl,prior⟩

theorem retiredByLoop {old active : StatId} {named : Option StatId} {s : StageFS}
    (binding : s.named = named.map key) (allowed : retireChecks old active named = ok true)
    (path : Payload → Nat) (events : List SweepEvent) :
    ∃ done t, sweepLoop (key old) path s events = ok (done,t) ∧
      Retirement (some (key old)) (key active) s t ∧ t.view (key active) = s.view (key active) := by
  obtain ⟨done,t,run,steps⟩ := sweepTotal (s := s) (fd := key old) .start path events
  exact ⟨done,t,run,checkedSweep binding allowed steps⟩


-- The final entry at the syscall can differ from the earlier verified name.
def detached (old : StatId) (done : Bool) (named : Option StatId)
    (atCall : FinalEntry) (effect : Bool) : Bool :=
  done && detachAllowed (key old) (named.map key) atCall && effect

theorem detachedIff (old : StatId) (done : Bool) (named : Option StatId)
    (atCall : FinalEntry) (effect : Bool) :
    detached old done named atCall effect = true ↔
      done = true ∧ named.map key = some (key old) ∧
      (∃ k, atCall = .directory k true) ∧ effect = true := by
  simp [detached,detachOnlyEmpty,and_assoc]

def lastCheck (old : StatId) (done : Bool) (named : Option StatId) : Result Bool :=
  if done then
    match named with
    | none => ok false
    | some entry => replica.same_object old entry
  else ok false

theorem lastCheckIff (old : StatId) (done : Bool) (named : Option StatId)
    (atCall : FinalEntry) (effect : Bool) :
    detached old done named atCall effect = true ↔
      lastCheck old done named = ok true ∧ (∃ k, atCall = .directory k true) ∧
      effect = true := by
  rw [detachedIff]
  cases done <;> cases named <;> simp [lastCheck,statEq]
  grind

theorem sweepRecoveryCTL {c q w last} (h : History c q (w,cleanup,running) last)
    {n xs g} (hist : CacheHistory n xs g false)
    (x : Gen) (alloc : cachedNext g false = some x.1)
    {other good state tag}
    (run : replica.publish (fileCallbacks x other good) ((g,false),none) x.2.1 =
      ok (.Published,state,tag))
    {old published : StatId} {named : Option StatId} {s : StageFS}
    (binding : s.named = named.map key) (allowed : retireChecks old published named = ok true)
    (path : Payload → Nat) (events : List SweepEvent)
    (finalName : Option StatId) (atCall : FinalEntry) (effect : Bool)
    (policy : ∀ y ∈ xs, y.2.1 = x.2.1)
    (extras : List String)
    (attrs : Side → Payload) (decode : Data → Option Replication.Bundle)
    (inner : Payload → Option Manifest)
    {before : Folders} (listed : ListsTree (folderParts before) xs)
    (rows : Nat → ReplicaSize.Row)
    (ev : FolderEvidence (Function.update before x (some (activeFolder s (key published) rows)))
      x (activeFolder s (key published) rows) inner decode (bundle w n attrs (chosen cleanup true))) :
    ∃ done t, sweepLoop (key old) path s events = ok (done,t) ∧
    let removed := detached old done finalName atCall effect
    ∀ es : List RawEntry, es.Perm (extras.map stagedDir ++ baseline (retainedGenerations xs x n removed) []) →
    let side := chosen cleanup true
    let v := MigrationCTL.version w side
    state = (x,false) ∧ t.view (key published) = s.view (key published) ∧
    replica.try_newest decimalProducer ⟨es,none,∅⟩ = ok (.Ok (some x)) ∧
    (∃ (diff : Bool) (d : Storage) (chain : ChainImage) (os : List Word)
      (group : Replication.Group Manifest (fullPlan d.crc chain os)) (vote : Concrete group)
      (len : Word) (size : Size) (slots : Slots) (f : PairDigest),
      x.2.2 = (if diff then .diff else .log) ∧
      vote.five = x.2.1 ∧ group.decode = dec f (ReplicaName.name x) inner ∧
      len.val = size.val ∧ slots.val = ((activeFolder t (key published) rows).rows x.2.1).map (ReplicaSize.gated len) ∧
      vote.slots = exactSlots size slots ∧
      ReplicaVote.read vote = ok (some (fullPlan d.crc chain os)) ∧
      readFull vote x.1 diff d = ok (some (raw chain.current.val)) ∧
      decoded decode x.1.val v.number (some (raw chain.current.val)) = some (attrs side,v)) ∧
    v.value.Valid ∧ Above v last ∧ AG engine (w,cleanup,recovered side) (guarantee engine last) := by
  obtain ⟨done,t,sweep,ret,_⟩ := retiredByLoop binding allowed path events
  refine ⟨done,t,sweep,?_⟩
  intro removed es order
  exact retireRecoveryCTL h hist x alloc run ret removed policy extras order attrs decode inner listed rows ev

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
