import ReplicaReobserve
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

theorem ceilingMono {r u : NamedRound} (x : DiskImage diff r) (y : DiskImage diff u)
    (sub : ∀ k ∈ footprint x, k ∈ footprint y) : x.ceiling ≤ y.ceiling := by
  have pos : 0 < (width r.store.five).val := by cases r.store.five <;> decide
  have last := sub _ (manifestMember x ((width r.store.five).val - 1) (by omega))
  unfold DiskImage.ceiling
  rcases (footprintSpec y _).mp last with ⟨i,hi,j,hj,file,hit,eq⟩|⟨j,hj,eq⟩
  · have lt := y.below i hi j hj file hit
    omega
  · omega

theorem epochLedger {s : Ledger diff} {t : Backed diff} {e}
    (one : epochRead s.now e t) :
    ∃ u : Ledger diff, u.now = t ∧ u.pending = s.pending ∧ u.readers = s.readers := by
  obtain ⟨_,_,_,_,bytes,ids,_⟩ := one
  have le := ceilingMono s.now.image t.image (by rw [ids]; exact fun _ h => h)
  have fits : FitsPins t (tagged s.pending ++ s.readers) := by
    intro p hp
    obtain ⟨agree,below⟩ := s.valid p hp
    exact ⟨by rw [bytes]; exact agree,le_trans below le⟩
  exact ⟨⟨t,s.pending,s.readers,fits⟩,rfl,rfl,rfl⟩

theorem epochSafe {s t : Ledger diff} {e}
    (one : epochRead s.now e t.now) (pins : t.readers = s.readers) : ReaderSafe s t := by
  obtain ⟨_,_,_,_,_,_,_,last,g,b,_⟩ := one
  have h : t.now.world.round.head = s.now.world.round.head := congrArg Prod.fst g
  apply readerSafeOf _ pins
  exact ⟨last.ge,by simp [Above,version,h,b]⟩

inductive MixedAction (diff : Bool) where
  | update (act : Policy diff)
  | observe (pick : (s : Ledger diff) → { e : FaultEpoch // admissible s.now e })

inductive MixedStep : Ledger diff → MixedAction diff → Ledger diff → Prop where
  | update {s t : Ledger diff} {act : Policy diff} {e}
      (step : cycleStep s (act s) e t) : MixedStep s (.update act) t
  | observe {s t : Ledger diff} {pick : (u : Ledger diff) → { e : FaultEpoch // admissible u.now e }}
      (step : epochRead s.now (pick s).val t.now)
      (pending : t.pending = s.pending) (pins : t.readers = s.readers) :
      MixedStep s (.observe pick) t

theorem mixedSafe {s t : Ledger diff} {a} (step : MixedStep s a t) : ReaderSafe s t := by
  cases step with
  | update h =>
    obtain ⟨hit,pins,_⟩ := cycleObservation h
    exact readerSafeOf (observedMonotone hit) pins
  | observe h _ pins => exact epochSafe h pins

theorem mixedTotal (s : Ledger diff) (ready : Renewable s.now) (a : MixedAction diff) :
    ∃ t, MixedStep s a t ∧ Renewable t.now := by
  cases a with
  | update act =>
    obtain ⟨e,t,step,renew⟩ := freshCycle s (act s)
    exact ⟨t,.update step,renew (.inl ready)⟩
  | observe pick =>
    obtain ⟨t,h⟩ := reobserveImage ready (pick s).val (pick s).property
    obtain ⟨u,rfl,pending,pins⟩ := epochLedger (s := s) h
    exact ⟨u,.observe h pending pins,h.2.2.2.1⟩

inductive MixedRun : Ledger diff → List (MixedAction diff) → List (Ledger diff) → Ledger diff → Prop where
  | nil (s) : MixedRun s [] [] s
  | cons {s t u a rest log} (step : MixedStep s a t) (tail : MixedRun t rest log u) :
      MixedRun s (a::rest) (t::log) u

theorem mixedExecution (s : Ledger diff) (ready : Renewable s.now) (actions : List (MixedAction diff)) :
    ∃ log t, MixedRun s actions log t ∧ Renewable t.now ∧ ∀ u ∈ log, Renewable u.now := by
  induction actions generalizing s with
  | nil => exact ⟨[],s,.nil s,ready,by simp⟩
  | cons a rest ih =>
    obtain ⟨t,step,h⟩ := mixedTotal s ready a
    obtain ⟨log,u,run,fresh,all⟩ := ih t h
    refine ⟨_,u,.cons step run,fresh,?_⟩
    intro v mem
    rcases List.mem_cons.mp mem with rfl|tail
    · exact h
    · exact all v tail

theorem interleavedCTL {s t : Ledger diff} {actions log} (run : MixedRun s actions log t) :
    ReaderSafe s t ∧ log.length = actions.length ∧
    ∀ u ∈ log, ReaderSafe s u ∧ ReaderSafe u t := by
  induction run with
  | nil => exact ⟨readerSafeOf ⟨le_rfl,RepeatedRecoveryCTL.same _⟩ rfl,rfl,by simp⟩
  | cons step _ ih =>
    have first := mixedSafe step
    obtain ⟨safe,len,all⟩ := ih
    refine ⟨first.trans safe,by simp [len],?_⟩
    intro u mem
    rcases List.mem_cons.mp mem with rfl|tail
    · exact ⟨first,safe⟩
    · obtain ⟨before,after⟩ := all u tail
      exact ⟨first.trans before,after⟩

theorem interleavedRead {s t : Ledger diff} {actions log} (run : MixedRun s actions log t)
    (tails : List String) (rows : List RawEntry) (perm : rows.Perm (dirents t.now.world.generations tails))
    (slots : Nat → ReplicaVote.Slots) (other : ImageReader) :
    readSelected s.now.world.round.head
      (earlyScan (imageEvents rows) (imageEvents rows).length) (atHead t.now.world slots other) =
      ok ([roundGen diff t.now.world.round],some (raw t.now.world.round.bytes.val)) :=
  readCurrent _ _ _ _ slots other ((fromPrior (interleavedCTL run).1).2.2 tails rows perm).1

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
