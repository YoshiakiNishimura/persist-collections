import ReplicaStrictPrefix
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

theorem cutHit (front rest : List RawPull) (g : Gen)
    (win : probeScan (strictProbes (front ++ rest)) = ok (.Ok (some g))) :
    strictScan front = ok (.Ok (some g)) ↔ .ok (some g) ∈ traceEvents front := by
  have cut : traceEvents front =
      (traceEvents (front ++ rest)).take (stream front).length := by
    have eq : stream (front ++ rest) = stream front ++ stream rest := by
      simp only [stream,strictProbes,List.map_append,List.filter_append]
    rw [traceEvents,traceEvents,eq,← probeCut]
  rw [strictCut front rest,earlyScan,replica.try_newest,tryLoop,Result.ok.injEq,cut]
  have h := prefixWinner (fullTrace win) (stream front).length
  cases eq : scanEvents none ((traceEvents (front ++ rest)).take (stream front).length) <;>
    rw [eq] at h <;> simpa [rustEvent] using h

theorem traceSource (front : List RawPull) (m : Word) (r : ImageReader) (g : Gen) (bytes : Data)
    (hit : readSelected m (strictScan front) r = ok ([g],some bytes)) :
    strictScan front = ok (.Ok (some g)) := by
  rw [strictCut front [],earlyScan,replica.try_newest,tryLoop] at hit ⊢
  cases h : scanEvents none ((traceEvents (front ++ [])).take (stream front).length) with
  | error code => rw [h] at hit; simp [rustEvent,readSelected,afterAcquire] at hit
  | ok v =>
    rw [h] at hit
    cases v with
    | none => rw [show rustEvent (.ok none) = .Ok none by rfl,noReadMissing] at hit; simp at hit
    | some a =>
      obtain ⟨n,value⟩ := a
      simp [rustEvent,readSelected,afterAcquire,decisionSpec] at hit
      by_cases pass : 0 < m.val ∧ m.val ≤ n.val
      · cases eq : r (n,value) <;> simp [pass,eq] at hit
        simp [rustEvent,hit.1]
      · simp [pass] at hit

theorem coverage {s t : Damaged diff} {ops log bs} (run : UnifiedRun s ops log bs t)
    (start : Word) (pos : 0 < start.val) (prior : start.val ≤ s.recovered.round.head.val) :
    ∃ m : Word, m.val = savedFloor start log ∧ ∀ front, Completes t.recovered front →
      (¬ ∃ x ∈ front, pullFault x) → ∀ slots other,
      readSelected m (strictScan front) (atHead t.recovered slots other) =
        ok ([roundGen diff t.recovered.round],some (raw (log.foldl advanceRead (readState s)).2.val)) ↔
      .ok (some (roundGen diff t.recovered.round)) ∈ traceEvents front := by
  obtain ⟨m,eq,_,success⟩ := privateOpen run start pos prior
  refine ⟨m,eq,?_⟩
  intro front completion good slots other
  obtain ⟨rest,listing,valid⟩ := completion good
  have clean := mt (rawFaults _).mp valid
  obtain ⟨tails,rows,after,walk,changes,paired⟩ := listing clean
  have accurate := cleanProbes paired clean
  have win := privateWinner _ tails walk changes accurate
  rw [← cutHit front rest _ win]
  refine ⟨traceSource _ _ _ _ _,?_⟩
  intro hit
  have full := success tails rows after _ walk changes accurate slots other
  rw [win] at full
  rw [hit]; exact full

def supplies (p : ProbeInput) (g : Gen) :=
  p.1 = some (ReplicaName.name g) ∧ p.2 () = .ok true

theorem suppliesIff (p : ProbeInput) (row : RawEntry) (g : Gen) (nz : g.1.val ≠ 0)
    (okRow : (metadataProbe p.1 p.2).2 = .ok row) :
    classifyRaw row = some (.generation g) ↔ supplies p g := by
  have a : ReplicaName.name g ≠ lockBytes := by simp [ReplicaName.name,fixed,lockBytes]
  have b : (ReplicaName.name g).take 9 ≠ privatePrefix := by simp [ReplicaName.name,fixed,privatePrefix]
  rw [rawGeneration]
  rcases p with ⟨_|bs,stat⟩
  · contradiction
  by_cases skip : bs = lockBytes ∨ bs.take 9 = privatePrefix
  · simp [metadataProbe,skip] at okRow
    subst row
    simp [supplies]; grind
  · cases h : stat () <;> simp [metadataProbe,skip,h,Except.map] at okRow
    subst row
    simp [supplies,h,nz]

theorem eventSupply (front rest : List ProbeInput) (g : Gen) (nz : g.1.val ≠ 0)
    (policy seen best found)
    (win : scanEvents best (probeEvents policy seen (front ++ rest)) = .ok found) :
    .ok (some g) ∈ probeEvents policy seen front ↔ ∃ p ∈ front, supplies p g := by
  induction front generalizing policy seen best with
  | nil => simp [probeEvents]
  | cons p ps ih =>
    rw [List.cons_append,probeEvents] at win
    rw [probeEvents]
    cases h : (metadataProbe p.1 p.2).2 <;> rw [h] at win
    · contradiction
    rename_i row
    have eq := suppliesIff p row g nz h
    cases c : classifyRaw row with
    | none => simp [c,scanEvents] at win
    | some kind =>
      cases kind <;> simp only [c,scanEvents] at win eq ⊢
      · simp [ih _ _ _ win,← eq]
      · simp [ih _ _ _ win,← eq]
      · split at win
        · rename_i pass
          rw [ite_eq_left pass]
          simp only [scanEvents] at win
          simp [ih _ _ _ win,← eq,eq_comm]
        · contradiction

def observedDir (xs : List RawPull) (g : Gen) :=
  ∃ b stat, Except.ok (b,stat) ∈ xs ∧ raw b.val = ReplicaName.name g ∧ stat () = .ok true

theorem streamSupply (xs : List RawPull) (g : Gen) :
    (∃ p ∈ stream xs, supplies p g) ↔ observedDir xs g := by
  constructor
  · rintro ⟨p,mem,h⟩
    obtain ⟨mapped,_⟩ := List.mem_filter.mp mem
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp mapped
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp my
    rcases x with code|⟨b,stat⟩
    · exact False.elim (by have := h.2; contradiction)
    by_cases good : (raw b.val).toByteArray.IsValidUTF8
    · simp [validatePull,good,asProbe,supplies] at h
      exact ⟨b,stat,mx,h⟩
    · simp [validatePull,good,asProbe,supplies,unavailableProbe] at h
  · rintro ⟨b,stat,mem,eq,hit⟩
    refine ⟨asProbe (validatePull (.ok (b,stat))),List.mem_filter.mpr
      ⟨List.mem_map_of_mem (List.mem_map_of_mem mem),?_⟩,?_⟩
    · simp only [validatePull,eq,ite_eq_left (asciiValid _ (asciiName g))]
      simp [keepProbe,keepName,asProbe,eq,ReplicaName.name,fixed]
    · simp [validatePull,eq,asciiValid _ (asciiName g),asProbe,supplies,hit]

theorem directoryCoverage {s t : Damaged diff} {ops log bs} (run : UnifiedRun s ops log bs t)
    (start : Word) (pos : 0 < start.val) (prior : start.val ≤ s.recovered.round.head.val) :
    ∃ m : Word, m.val = savedFloor start log ∧ ∀ front, Completes t.recovered front →
      (¬ ∃ x ∈ front, pullFault x) → ∀ slots other,
      readSelected m (strictScan front) (atHead t.recovered slots other) =
        ok ([roundGen diff t.recovered.round],some (raw (log.foldl advanceRead (readState s)).2.val)) ↔
      observedDir front (roundGen diff t.recovered.round) := by
  obtain ⟨m,eq,answer⟩ := coverage run start pos prior
  refine ⟨m,eq,?_⟩
  intro front completion good slots other
  rw [answer front completion good slots other,← streamSupply]
  obtain ⟨rest,listing,valid⟩ := completion good
  have clean := mt (rawFaults _).mp valid
  obtain ⟨tails,rows,after,walk,changes,paired⟩ := listing clean
  have win := fullTrace (privateWinner _ tails walk changes (cleanProbes paired clean))
  have splitStream : stream (front ++ rest) = stream front ++ stream rest := by
    simp only [stream,strictProbes,List.map_append,List.filter_append]
  rw [traceEvents,splitStream] at win
  have positive := livePositive (cacheInvariant (crashInvariant t.recovered.history).2.1).1
  exact eventSupply _ _ _ (Nat.ne_of_gt positive) _ _ _ _ win

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
