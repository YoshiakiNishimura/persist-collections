import ReplicaBootChoice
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

-- Local addresses are relative to the newly pinned temporary directory.
def freshStage : DiskBytes := fun _ => none
def freshLife : Lifetimes := fun _ => 0
def freshObjects (d : DiskBytes) : Objects := fun k _ => d k

structure BootEvent where
  outcome : replica.Outcome
  listing : List RawEntry
  generation : Gen
  verified : Prop

inductive BootEpoch : BootEvent → Prop where
  | rejected {pre body trailer attempt base other five disk}
      (run : replica.publish (diskPublisher pre body trailer attempt base other)
        freshStage five = ok (.Rejected,disk))
      (kind : UnitKind) (tails : List String) {es : List RawEntry}
      (listing : ∀ good saved, replica.publish (jointRecorder other good freshLife 0)
        (none,[none]) five = ok (.Rejected,saved,[none]) →
        ∃ (ops : List LaterEdit) (binding : Option Nat → Option Nat), (∀ k, binding k ∈ jointHistory (saved,[none]) ops k) ∧
          es.Perm (firstListing five kind (decide (binding none = some 0)) tails)) :
      BootEpoch ⟨.Rejected,es,firstGen five kind,False⟩
  | accepted {pre body a attempt base five disk f other r}
    (kind : UnitKind) (named : raw pre.val = ReplicaName.name (firstGen five kind))
    (enc : replica.seal_trailer pairAdapter f pre body = ok a)
    (run : replica.publish (diskPublisher pre body (Array.to_slice a) attempt base other) freshStage five = ok (r,disk))
    (accepted : r ≠ .Rejected)
    {new} (binding : Option Nat → Option Nat) (tails : List String) {es : List RawEntry}
    (order : es.Perm (baseline ((firstNamespace (firstGen five kind) disk (decide (binding none = some new)) (acceptedPhase r)).map Prod.fst) tails))
    (fs : Inodes) (fault : Nat → ReplicaSize.Row)
    (ops : List LaterEdit) (away : ∀ op ∈ ops, awayFromStage base (width five).val op)
    (crash : ∀ k, binding k ∈ jointHistory (acceptedHistory freshLife new r) ops k)
    (stable : prefixVisible (decide (binding none = some new)) (acceptedPhase r) = true → ∀ i, i < (width five).val → base+i ∉ fs.bad →
      (fs.stored (base+i)).map (fun v => v.val) = reopenObjects (fun k => binding (some k)) (freshObjects disk) (base+i))
    (budget : prefixVisible (decide (binding none = some new)) (acceptedPhase r) = true → 2 * localFaults fs base five < (width five).val) :
      BootEpoch ⟨r,es,firstGen five kind,EnvelopeRead five (manifestRows fs base five fault) f pre body⟩

def Resolved (e : BootEvent) : Prop :=
  (e.outcome ≠ .Published ∧ BootAbsent e.listing) ∨
  (e.outcome ≠ .Rejected ∧ BootPresent e.listing e.generation ∧ e.verified ∧
    CacheHistory 1 [e.generation] e.generation false)

theorem resolveEpoch {e} (epoch : BootEpoch e) : Resolved e := by
  cases epoch with
  | @rejected pre body trailer attempt base other five disk run kind tails es listing =>
    obtain ⟨_,good,saved,pub,retry⟩ := rejectedDiskRetry run freshLife 0 kind
    obtain ⟨ops,binding,crash,order⟩ := listing good saved pub
    obtain ⟨lost,permit,scan⟩ := retry ops binding crash tails es order
    simp [lost,firstListing] at order
    exact .inl ⟨by simp,⟨tails,order⟩,permit,scan⟩
  | @accepted pre body a attempt base five disk f other r kind named enc run accepted new binding
      tails es order fs fault ops away crash stable budget =>
    have split := firstCreationResolve kind named enc run accepted binding tails order fs fault
      (o := freshObjects disk) rfl (.initial freshLife freshStage) .nil ops away crash stable budget
    rcases split with ⟨uncertain,_,absent⟩ | ⟨_,present,vote⟩
    · exact .inl ⟨by simp [uncertain],absent⟩
    · exact .inr ⟨accepted,present,vote,firstCache five kind⟩

-- The next create uses exactly the last recovered listing as its guard.
inductive BootChain : List BootEvent → BootEvent → Prop where
  | first {e} (step : BootEpoch e) : BootChain [] e
  | retry {past prev e} (history : BootChain past prev)
      (guard : createPermitted prev.listing = ok true)
      (step : BootEpoch e) : BootChain (prev::past) e

theorem repeatedRollback {past e} (chain : BootChain past e) :
    (∀ old ∈ past, old.outcome ≠ .Published ∧ BootAbsent old.listing) ∧ Resolved e := by
  induction chain with
  | first step => exact ⟨by simp,resolveEpoch step⟩
  | retry _ guard step ih =>
    refine ⟨?_,resolveEpoch step⟩
    intro old mem
    rcases List.mem_cons.mp mem with rfl | earlier
    · rcases ih.2 with absent | ⟨_,present,_⟩
      · exact absent
      · have eq := guard.symm.trans present.1
        simp at eq
    · exact ih.1 old earlier

theorem visibleIsLast {past e} (chain : BootChain past e) {old x}
    (mem : old ∈ past) (visible : BootPresent old.listing x) : False :=
  exclusiveBoot visible ((repeatedRollback chain).1 old mem).2

theorem failedStageEpoch (pre body trailer : Buffer) (attempt : Nat → Attempt)
    (five : Bool) (kind : UnitKind) (tails : List String) :
    BootEpoch ⟨.Rejected,baseline [] tails,firstGen five kind,False⟩ := by
  have failed : replica.publish (diskPublisher pre body trailer attempt 0 (fun _ => false))
      freshStage five = ok (.Rejected,freshStage) := by simp [replica.publish,diskPublisher]
  refine .rejected failed kind tails ?_
  intro good saved pub
  simp [replica.publish,jointRecorder] at pub
  subst saved
  exact ⟨[],fun _ => none,by intro k; cases k <;> simp [jointHistory],by simp [firstListing]⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
