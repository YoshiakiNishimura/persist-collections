import ReplicaFirstCreate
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

-- Successful rename and successful subsequent parent sync, tracked separately.
def publicationFlags (other : replica.Barrier → Bool) (good : Nat → Bool) :
    replica.Publication (Bool × Bool) where
  run flags op :=
    let pass := match op with
      | .Slot i => good i.val
      | _ => other op
    let next := match op with
      | .Rename => (pass,flags.2)
      | .SyncParent => (flags.1,pass)
      | _ => flags
    ok (pass,next)

def flagsAfter : replica.Outcome → Bool × Bool
  | .Rejected => (false,false)
  | .Uncertain => (true,false)
  | .Published => (true,true)

theorem publicationFlagsEq {other good five r}
    (run : replica.publish (barriers other good) () five = ok (r,())) :
    replica.publish (publicationFlags other good) (false,false) five = ok (r,flagsAfter r) := by
  cases five <;> simp [replica.publish,publicationFlags,barriers] at run ⊢
  all_goals split_ifs at run <;> simp at run <;> subst r <;> simp_all [flagsAfter]

def rebootVisible (flags : Bool × Bool) (pendingSurvives : Bool) :=
  flags.1 && (flags.2 || pendingSurvives)

def firstVisible (pending : Bool) : replica.Outcome → Bool
  | .Rejected => false
  | .Uncertain => pending
  | .Published => true

theorem firstBarrier {five kind other good r state tag}
    (run : replica.publish (fileCallbacks (firstGen five kind) other good)
      (((0#u64,five,kind),false),none) five = ok (r,state,tag))
    {flags} (effects : replica.publish (publicationFlags other good) (false,false) five =
      ok (r,flags)) (pendingSurvives : Bool) (tails : List String) {es : List RawEntry}
    (order : es.Perm (firstListing five kind (rebootVisible flags pendingSurvives) tails)) :
    let visible := firstVisible pendingSurvives r
    flags = flagsAfter r ∧ state = cacheAfter (0#u64,five,kind) (firstGen five kind) r ∧
    createPermitted es = ok (!visible) ∧
    replica.try_newest decimalProducer ⟨es,none,∅⟩ =
      ok (.Ok (if visible then some (firstGen five kind) else none)) := by
  obtain ⟨plain,cache⟩ := barrierCacheRun (callbackSpec run).1
  rw [publicationFlagsEq plain,Result.ok.injEq,Prod.mk.injEq] at effects
  rw [← effects.2] at order ⊢
  refine ⟨rfl,cache,?_,?_⟩
  · rw [firstRetry five kind _ tails order]
    cases r <;> simp [rebootVisible,flagsAfter,firstVisible]
  · rw [firstScan five kind _ tails order]
    cases pendingSurvives <;> cases r <;> simp [rebootVisible,flagsAfter,firstVisible]

theorem firstDisk {pre body trailer attempt base other start five r finish}
    (run : replica.publish (diskPublisher pre body trailer attempt base other)
      start five = ok (r,finish)) (accepted : r ≠ .Rejected)
    (kind : UnitKind) (pending : Bool) (tails : List String) {es : List RawEntry}
    (order : es.Perm (firstListing five kind (rebootVisible (flagsAfter r) pending) tails)) :
    createPermitted es = ok (!(firstVisible pending r)) ∧
    replica.try_newest decimalProducer ⟨es,none,∅⟩ =
      ok (.Ok (if firstVisible pending r then some (firstGen five kind) else none)) := by
  obtain ⟨tag,cb,_⟩ := diskCallbacks run accepted (0#u64,five,kind) (firstGen five kind)
  have flags := publicationFlagsEq (publishSequence run accepted).2
  exact (firstBarrier cb flags pending tails order).2.2

theorem firstDiskWire {pre body attempt base other start five r finish limit}
    (kind : UnitKind) (f : PairDigest) (a : Array Std.U8 4#usize)
    (named : raw pre.val = ReplicaName.name (firstGen five kind))
    (enc : replica.seal_trailer pairAdapter f pre body = ok a)
    (run : replica.publish (diskPublisher pre body (Array.to_slice a) attempt base
      (checkedStage pre.len body.len limit other)) start five = ok (r,finish))
    (accepted : r ≠ .Rejected) (pending : Bool) (tails : List String) {es : List RawEntry}
    (order : es.Perm (firstListing five kind (rebootVisible (flagsAfter r) pending) tails)) :
    (∀ i, i < (width five).val → (asItems finish (base+i)).map (fun v => raw v.val) =
       some (wire f (ReplicaName.name (firstGen five kind)) (raw body.val))) ∧
    createPermitted es = ok (!(firstVisible pending r)) ∧
    replica.try_newest decimalProducer ⟨es,none,∅⟩ =
      ok (.Ok (if firstVisible pending r then some (firstGen five kind) else none)) := by
  refine ⟨?_,firstDisk run accepted kind pending tails order⟩
  obtain ⟨seq,pub⟩ := publishSequence run accepted
  have fit := acceptedCapacity f pre body limit other _ pub accepted
  have bound : limit.val ≤ Usize.max := by scalar_tac
  obtain ⟨_,complete⟩ := acceptedStore enc pub accepted (fit.trans bound) (asItems start) base
  intro i hi
  rw [(sequenceStore seq).1,← named]
  obtain ⟨stored,eq⟩ := complete i hi
  rw [← eq]
  simpa [Option.map_map,Function.comp_def] using congrArg (Option.map raw) stored

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
