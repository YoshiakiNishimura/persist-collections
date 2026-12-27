import ReplicaPartialWalk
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

def InGap (w : World diff) (front : List RawPull) (m : Word) :=
  ∃ g : Gen, observedDir front g ∧ m.val ≤ g.1.val ∧ g.1.val < w.round.head.val

theorem walkSelection (w : World diff) (front : List RawPull) (rest : List RawEntry)
    (listing : PartialListing w front rest) (good : ¬ ∃ x ∈ front, pullFault x)
    (m : Word) (pos : 0 < m.val) (reader : ImageReader) :
    readSelected m (strictScan front) reader = ok ([],none) ∨
    observedDir front (roundGen diff w.round) ∨ InGap w front m := by
  have win := probeTrace (walkWinner w front rest listing good)
  rw [List.filter_append] at win
  let suffix := (rest.map probeOf).filter keepProbe
  change scanEvents none (probeEvents none [] (stream front ++ suffix)) = _ at win
  rw [strictScan,rawScanEq,codedScan,replica.try_newest,tryLoop]
  change readSelected m (ok (rustEvent (scanEvents none (traceEvents front)))) reader = _ ∨ _
  cases h : scanEvents none (traceEvents front) with
  | error code => left; simp [rustEvent,readSelected,afterAcquire]
  | ok v =>
    cases v with
    | none => exact .inl (noReadMissing m reader)
    | some a =>
      by_cases lt : a.1.val < m.val
      · exact .inl (noReadStale m a reader lt)
      have mem := (prefixWinner h (traceEvents front).length).mp (by simpa using h)
      have seen : observedDir front a := by
        rw [← streamSupply,← eventSupply (stream front) suffix _ (by omega) _ _ _ _ win]
        simpa [traceEvents] using mem
      by_cases older : a.1.val < w.round.head.val
      · exact .inr (.inr ⟨a,seen,by omega,older⟩)
      have same := suffixWinner (v := a) win (stream front).length
        (by rw [← probeCut]; exact h) (Nat.le_of_not_gt older)
      exact .inr (.inl (same ▸ seen))

theorem gapSafe {s t : Damaged diff} {ops log bs} (run : UnifiedRun s ops log bs t)
    (start : Word) (pos : 0 < start.val) (prior : start.val ≤ s.recovered.round.head.val) :
    ∃ m : Word, m.val = savedFloor start log ∧ ∀ front,
      ((¬ ∃ x ∈ front, pullFault x) → ∃ rest, PartialListing t.recovered front rest) →
      (observedDir front (roundGen diff t.recovered.round) ∨ ¬ InGap t.recovered front m) →
      ∀ slots other, let answer := readSelected m (strictScan front) (atHead t.recovered slots other)
      answer = ok ([],none) ∨
      answer = ok ([roundGen diff t.recovered.round],some (raw (log.foldl advanceRead (readState s)).2.val)) := by
  obtain ⟨m,eq,recover⟩ := walkRecovery run start pos prior
  obtain ⟨_,eq',positive,_⟩ := floorWord run start pos prior
  refine ⟨m,eq,?_⟩
  intro front listing safe slots other
  by_cases bad : ∃ x ∈ front, pullFault x
  · exact .inl (strictFailure _ ((rawFaults _).mpr bad) _ _)
  obtain ⟨rest,valid⟩ := listing bad
  rcases walkSelection _ _ _ valid bad m (by omega) (atHead t.recovered slots other) with stop|hit|gap
  · exact .inl stop
  · exact .inr ((recover front listing slots other).mpr ⟨bad,hit⟩)
  · exact .inr ((recover front listing slots other).mpr ⟨bad,safe.resolve_right (not_not.mpr gap)⟩)

theorem prefixDominates {xs : List ScanEvent} {best out} (success : scanEvents best xs = .ok out)
    (k : Nat) (n : Nat)
    (candidate : ∃ g : Gen, n ≤ g.1.val ∧ (best = some g ∨ .ok (some g) ∈ xs.take k)) :
    ∃ a : Gen, scanEvents best (xs.take k) = .ok (some a) ∧ n ≤ a.1.val := by
  induction xs generalizing best k with
  | nil =>
    obtain ⟨g,ge,h⟩ := candidate
    simp at h
    exact ⟨g,by simp [scanEvents,h],ge⟩
  | cons x xs ih =>
    cases k with
    | zero =>
      obtain ⟨g,ge,h⟩ := candidate
      simp at h
      exact ⟨g,by simp [scanEvents,h],ge⟩
    | succ k =>
      rcases x with code|(_|v)
      · contradiction
      · exact ih (best := best) success k (by simpa using candidate)
      · apply ih (best := ReplicaStorage.choose best v) success k
        obtain ⟨g,ge,h⟩ := candidate
        simp only [List.take_succ_cons,List.mem_cons,Except.ok.injEq,Option.some.injEq] at h
        rcases h with rfl|rfl|mem
        · simp only [ReplicaStorage.choose]
          split
          · exact ⟨_,ge,.inl rfl⟩
          · exact ⟨v,by omega,.inl rfl⟩
        · cases best with
          | none => exact ⟨_,ge,.inl rfl⟩
          | some a =>
            simp only [ReplicaStorage.choose]
            split
            · exact ⟨a,by omega,.inl rfl⟩
            · exact ⟨_,ge,.inl rfl⟩
        · exact ⟨g,ge,.inr mem⟩

def StalePick (w : World diff) (front : List RawPull) (m : Word) :=
  ∃ a : Gen, strictScan front = ok (.Ok (some a)) ∧ m.val ≤ a.1.val ∧ a.1.val < w.round.head.val

theorem pickedRead {front : List RawPull} {m : Word} {a : Gen}
    (pick : strictScan front = ok (.Ok (some a))) (pos : 0 < m.val) (ge : m.val ≤ a.1.val)
    (reader : ImageReader) :
    readSelected m (strictScan front) reader = (do let bytes ← reader a; ok ([a],bytes)) := by
  obtain ⟨n,v⟩ := a
  simp only at ge
  simp [readSelected,pick,afterAcquire,decisionSpec,pos,ge]

theorem staleIff (w : World diff) (front : List RawPull) (m : Word) (pos : 0 < m.val)
    (listing : (¬ ∃ x ∈ front, pullFault x) → ∃ rest, PartialListing w front rest) :
    StalePick w front m ↔ (¬ ∃ x ∈ front, pullFault x) ∧
      ¬ observedDir front (roundGen diff w.round) ∧ InGap w front m := by
  constructor
  · rintro ⟨a,pick,ge,lt⟩
    let r : ImageReader := fun _ => ok none
    have read := pickedRead pick pos ge r
    have notEmpty : readSelected m (strictScan front) r ≠ ok ([],none) := by
      rw [read]; simp [r]
    have good : ¬ ∃ x ∈ front, pullFault x :=
      fun fault => notEmpty (strictFailure _ ((rawFaults _).mpr fault) m r)
    obtain ⟨rest,valid⟩ := listing good
    have missed : ¬ observedDir front (roundGen diff w.round) := by
      intro h
      have eq := (walkHit _ _ _ valid good).mpr h
      rw [pick] at eq
      simp at eq
      subst a
      exact (Nat.lt_irrefl _) lt
    exact ⟨good,missed,((walkSelection _ _ _ valid good m pos r).resolve_left notEmpty).resolve_left missed⟩
  · rintro ⟨good,missed,g,seen,ge,_⟩
    obtain ⟨rest,valid⟩ := listing good
    have win := probeTrace (walkWinner w front rest valid good)
    rw [List.filter_append] at win
    let suffix := (rest.map probeOf).filter keepProbe
    change scanEvents none (probeEvents none [] (stream front ++ suffix)) = _ at win
    have mem := (eventSupply (stream front) suffix g (by omega) _ _ _ _ win).mpr
      ((streamSupply _ _).mpr seen)
    have candidate := prefixDominates win (stream front).length m.val
      ⟨g,ge,.inr (by rw [← probeCut]; exact mem)⟩
    obtain ⟨a,selected,bound⟩ := candidate
    have pick : strictScan front = ok (.Ok (some a)) := by
      rw [← probeCut] at selected
      rw [strictScan,rawScanEq,codedScan,replica.try_newest,tryLoop]
      change ok (rustEvent (scanEvents none (probeEvents none [] (stream front)))) = _
      rw [selected]; rfl
    refine ⟨a,pick,bound,?_⟩
    apply Nat.lt_of_not_ge
    intro hi
    have same := suffixWinner win _ selected hi
    exact missed ((walkHit _ _ _ valid good).mp (same ▸ pick))

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
