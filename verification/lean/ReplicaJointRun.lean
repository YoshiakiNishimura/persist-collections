import ReplicaReservations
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

theorem appendUnified {s t u : Damaged diff} {ps log bs qs more fs}
    (left : UnifiedRun s ps log bs t) (right : UnifiedRun t qs more fs u) :
    UnifiedRun s (ps ++ qs) (log ++ more) (bs ++ fs) u := by
  induction left with
  | nil => exact right
  | write h step _ ih => exact .write h step (ih right)
  | repair h step _ ih => exact .repair h step (ih right)
  | fault h _ ih => exact .fault h (ih right)

inductive JointRun (s : Damaged diff) : Damaged diff → List PublicStep →
    List (Option Word) → Pending → Prop where
  | start : JointRun s s [] [] .idle
  | reserve {t log slots} : JointRun s t log slots .idle → JointRun s t log slots .reserved
  | publish {t u log slots p x} : JointRun s t log slots .reserved →
      UnifiedRun t [p] [x] [] u →
      JointRun s u (log ++ [x]) slots (.attempted x.reply)
  | fault {t u log slots phase p xs} : JointRun s t log slots phase →
      UnifiedRun t [p] [] [xs] u → JointRun s u log slots phase
  | finish {t log slots row} : JointRun s t log slots (.attempted row) →
      JointRun s t log (slots ++ [receiptInput row]) .idle
  | crash {t log slots phase after} : JointRun s t log slots phase →
      List.Forall₂ (fun a b => b = none ∨ b = a) (slotImage slots phase) after →
      JointRun s t log after .idle

theorem projectJoint {s t : Damaged diff} {log slots phase} (run : JointRun s t log slots phase) :
    ∃ ps bs rows, UnifiedRun s ps log bs t ∧ JournalRun rows slots phase ∧
      rowImage rows phase = log.map PublicStep.reply := by
  induction run with
  | start => exact ⟨[],[],[],.nil,.start,rfl⟩
  | reserve _ ih =>
    obtain ⟨_,_,_,disk,journal,eq⟩ := ih
    exact ⟨_,_,_,disk,.reserve journal,eq⟩
  | publish _ step ih =>
    obtain ⟨_,_,rows,disk,journal,eq⟩ := ih
    refine ⟨_,_,rows,appendUnified disk step,.publish _ journal,?_⟩
    simp [rowImage] at eq
    simp [rowImage,eq]
  | fault _ step ih =>
    obtain ⟨_,_,_,disk,journal,eq⟩ := ih
    have next := appendUnified disk step
    rw [List.append_nil] at next
    exact ⟨_,_,_,next,journal,eq⟩
  | finish _ ih =>
    obtain ⟨_,_,_,disk,journal,eq⟩ := ih
    exact ⟨_,_,_,disk,.finish journal,eq⟩
  | crash _ loss ih =>
    obtain ⟨_,_,_,disk,journal,eq⟩ := ih
    exact ⟨_,_,_,disk,.crash journal loss,eq⟩

theorem jointCTL {s t : Damaged diff} {log slots phase} (run : JointRun s t log slots phase)
    (start : Word) (exactStart : start.val = s.recovered.round.head.val) :
    0 < start.val ∧ ∃ final, checkedReplay (start,start) (slotImage slots phase) = ok (some final) ∧
      final.1.val ≤ t.recovered.round.head.val ∧ t.recovered.round.head.val ≤ final.2.val ∧
      AG (machine diff) (point t.recovered) (guarantee (machine diff) (version s.recovered)) ∧
      ∀ front, ((¬ ∃ x ∈ front, pullFault x) → ∃ rest, PartialListing t.recovered front rest) →
      ∀ images other, exactRead final.2 front (atHead t.recovered images other) =
        if (¬ ∃ x ∈ front, pullFault x) ∧ observedDir front (roundGen diff t.recovered.round) ∧
          final.2.val = t.recovered.round.head.val then
          ok ([roundGen diff t.recovered.round],some (raw (log.foldl advanceRead (readState s)).2.val))
        else ok ([],none) := by
  obtain ⟨_,_,_,disk,journal,aligned⟩ := projectJoint run
  exact journalCTL disk start exactStart journal aligned

theorem embedUnified {s t u : Damaged diff} {ps log bs prior slots}
    (disk : UnifiedRun t ps log bs u) (prefixRun : JointRun s t prior slots .idle) :
    JointRun s u (prior ++ log) (slots ++ (log.map PublicStep.reply).map receiptInput) .idle := by
  induction disk generalizing prior slots with
  | nil => simpa using prefixRun
  | @write s u v p ps a e log bs cmd step _ ih =>
    have one : UnifiedRun s [p] [⟨e,u.recovered.round.head.val,some a.request.bytes⟩] [] u :=
      .write cmd step .nil
    simpa using ih (.finish (.publish (.reserve prefixRun) one))
  | @repair s u v p ps a e log bs cmd step _ ih =>
    have one : UnifiedRun s [p] [⟨e,u.recovered.round.head.val,none⟩] [] u :=
      .repair cmd step .nil
    simpa using ih (.finish (.publish (.reserve prefixRun) one))
  | @fault s v p ps xs bound log bs cmd _ ih =>
    have one : UnifiedRun s [p] [] [xs] (moreDamage s xs bound) := .fault cmd .nil
    exact ih (.fault prefixRun one)

theorem stranded {s t : Damaged diff} {log slots} (run : JointRun s t log slots .idle) :
    JointRun s t log (slots ++ [none]) .idle := by
  apply JointRun.crash (.reserve run)
  change List.Forall₂ _ (slots ++ [none]) (slots ++ [none])
  suffices ∀ xs : List (Option Word), List.Forall₂ (fun a b => b = none ∨ b = a) xs xs from this _
  intro xs
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (.inr rfl) ih

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
