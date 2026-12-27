import ReplicaWholeBootCTL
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

def WholeRecovered (w : MigrationCTL.Window) (r : replica.Outcome)
    (last : Version PersistCollections.State) (es : List RawEntry) (five : Bool)
    (rows : List ReplicaSize.Row) (f : PairDigest) (attrs : Side → Payload)
    (decode : Data → Option Replication.Bundle) : Prop :=
  let v := MigrationCTL.version w .target
  decodeWhole es rows f decode v.number = ok (some (attrs .target,v)) ∧
  CacheHistory 1 [firstGen five .whole] (firstGen five .whole) false ∧
  v.value.Valid ∧ Above v last ∧
  AG engine (w,bootPhase r,recovered .target) (guarantee engine last)

theorem observedBootCTL {c q w last r}
    (h : History c q (w,bootPhase r,running) last)
    {pre body a attempt base start five disk f other}
    (named : raw pre.val = ReplicaName.name (firstGen five .whole))
    (enc : replica.seal_trailer pairAdapter f pre body = ok a)
    (run : replica.publish (diskPublisher pre body (Array.to_slice a) attempt base other) start five = ok (r,disk))
    (accepted : r ≠ .Rejected)
    {new} (binding : Option Nat → Option Nat) (tails : List String) {es : List RawEntry}
    (order : es.Perm (baseline ((firstNamespace (firstGen five .whole) disk (decide (binding none = some new)) (acceptedPhase r)).map Prod.fst) tails))
    (fs : Inodes) (fault : Nat → ReplicaSize.Row)
    {t o p} (before : visibleObjects t o = disk) {cuts} (trace : RetryTrace cuts t start) (writes : CutWrites cuts o p)
    (ops : List LaterEdit) (away : ∀ op ∈ ops, awayFromStage base (width five).val op)
    (crash : ∀ k, binding k ∈ jointHistory (acceptedHistory t new r) ops k)
    (stable : prefixVisible (decide (binding none = some new)) (acceptedPhase r) = true → ∀ i, i < (width five).val → base+i ∉ fs.bad →
      (fs.stored (base+i)).map (fun v => v.val) = reopenObjects (fun k => binding (some k)) p (base+i))
    (budget : prefixVisible (decide (binding none = some new)) (acceptedPhase r) = true → 2 * localFaults fs base five < (width five).val)
    (attrs : Side → Payload) (decode : Data → Option Replication.Bundle)
    (codec : decode (raw body.val) = some (bundle w 0 attrs .target)) :
    (r = .Uncertain ∧ binding none = none ∧ BootAbsent es ∧
      ∀ rev, decodeWhole es (manifestRows fs base five fault) f decode rev = ok none) ∨
    (binding none = some new ∧ BootPresent es (firstGen five .whole) ∧
      WholeRecovered w r last es five (manifestRows fs base five fault) f attrs decode) := by
  have outcome := firstCreationResolve .whole named enc run accepted binding tails order
    fs fault before trace writes ops away crash stable budget
  rcases outcome with ⟨uncertain,lost,absent⟩ | ⟨kept,present,vote⟩
  · refine .inl ⟨uncertain,lost,absent,?_⟩
    intro rev
    simp [decodeWhole,openWhole,absent.2.2]
  · exact .inr ⟨kept,present,wholeBootCTL h accepted present named vote attrs decode codec⟩

theorem retainedRetryCTL {c q w last}
    (h : History c q (w,bootPhase .Published,running) last)
    (attrs : Side → Payload) (decode : Data → Option Replication.Bundle)
    {old payload trailer : Buffer} (x y z : Nat → Chunks)
    (base : Nat) {j : Nat} {wide : Bool} (index : j < (width wide).val)
    (cover : ∀ i, i ≤ j → Covers (x i) old ∧ Covers (y i) payload ∧ Covers (z i) trailer)
    (damage : Nat → ByteWrite.Bytes → Option ByteWrite.Bytes)
    {pre body f a} (five : Bool) (limit : Std.Usize)
    (named : raw pre.val = ReplicaName.name (firstGen five .whole))
    (enc : replica.seal_trailer pairAdapter f pre body = ok a)
    (fit : replica.fits_envelope pre.len body.len limit = ok true)
    (junk : Nat → Item) (fault : Nat → ReplicaSize.Row)
    (tails : List String) {es : List RawEntry} (listing : es.Perm (baseline [] tails))
    {after : List RawEntry} (scan : after.Perm (baseline [firstGen five .whole] tails))
    (codec : decode (raw body.val) = some (bundle w 0 attrs .target)) :
    let fresh := base + (width wide).val
    ∃ failed disk, replica.publish (diskPublisher old payload trailer (syncScript x y z j) base
        (bootBarriers true)) freshStage wide = ok (.Rejected,failed) ∧
      createPermitted es = ok true ∧
      replica.publish (diskPublisher pre body (Array.to_slice a)
        (fun _ => transferAttempt fullEvents pre body (Array.to_slice a)) fresh
        (checkedStage pre.len body.len limit (bootBarriers true))) (residualStage failed damage) five =
        ok (.Published,disk) ∧
      (∀ k, k < fresh → disk k = residualStage failed damage k) ∧
      BootPresent after (firstGen five .whole) ∧
      WholeRecovered w .Published last after five (bootRows disk fresh five junk fault) f attrs decode := by
  obtain ⟨failed,disk,run,guard,pub,frame,present,vote⟩ :=
    retainedRetry x y z base index cover damage five limit .whole named enc fit junk fault tails listing scan
  exact ⟨failed,disk,run,guard,pub,frame,present,
    wholeBootCTL h (by simp) present named vote attrs decode codec⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
