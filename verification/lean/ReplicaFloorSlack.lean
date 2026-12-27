import ReplicaWalkGap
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

-- Event tags only. The actual head is not an input to the fold.
def slackStep (n : Nat) (e : Event) : Nat :=
  if replied e then 0 else
    match e with
    | some (.Uncertain,some .SyncParent) => n + 1
    | _ => n

theorem slackReceipt {old row} (h : receipt old row) (last slack : Nat)
    (bound : old ≤ last + slack) :
    row.2 ≤ recordAck last row + slackStep slack row.1 := by
  cases ack : replied row.1 with
  | true => simp [recordAck,slackStep,ack]
  | false =>
    by_cases advanced : row.2 = old + 1
    · have uncertain := h.2.2.2 advanced ack
      simp [recordAck,slackStep,uncertain,replied,returnsError]; omega
    · have hi := h.2.1
      have lower : slack ≤ slackStep slack row.1 := by
        simp only [slackStep,ack,Bool.false_eq_true,ite_false]
        split <;> omega
      simp only [recordAck,ack,Bool.false_eq_true,ite_false]
      omega

theorem slackLedger {n xs m} (run : Receipts n xs m) (last slack : Nat)
    (bound : n ≤ last + slack) :
    m ≤ xs.foldl recordAck last + (xs.map Prod.fst).foldl slackStep slack := by
  induction run generalizing last slack with
  | nil => exact bound
  | cons step _ ih => exact ih _ _ (slackReceipt step last slack bound)

def remainingSlack (log : List PublicStep) (initial : Nat) :=
  (log.map PublicStep.event).foldl slackStep initial

theorem headBound {s t : Damaged diff} {ops log bs} (run : UnifiedRun s ops log bs t)
    (start : Word) (initial : Nat) (bound : s.recovered.round.head.val ≤ start.val + initial) :
    t.recovered.round.head.val ≤ savedFloor start log + remainingSlack log initial := by
  have h := slackLedger (unifiedInvariant run).2.1 _ _ bound
  simpa only [List.map_map,savedFloor,remainingSlack,Function.comp_def,PublicStep.reply] using h

theorem slackReset (before after : List PublicStep) (x : PublicStep)
    (ack : replied x.event = true) (initial : Nat) :
    remainingSlack (before ++ x :: after) initial = remainingSlack after 0 := by
  simp [remainingSlack,List.foldl_append,slackStep,ack]

theorem slackCTL {s t : Damaged diff} {ops log bs} (run : UnifiedRun s ops log bs t)
    (start : Word) (prior : start.val ≤ s.recovered.round.head.val)
    (initial : Nat) (bound : s.recovered.round.head.val ≤ start.val + initial) :
    savedFloor start log ≤ t.recovered.round.head.val ∧
    t.recovered.round.head.val ≤ savedFloor start log + remainingSlack log initial ∧
    AG (machine diff) (point t.recovered) (guarantee (machine diff) (version s.recovered)) := by
  obtain ⟨_,lo,_,ctl⟩ := unifiedCTL run start.val prior
  exact ⟨lo,headBound run start initial bound,ctl⟩

def flagStep (n : Nat) (accepted : Bool) := if accepted then 0 else n + 1

def flags (log : List PublicStep) := log.map (fun x => replied x.event)

theorem flagBound (log : List PublicStep) (initial upper : Nat) (le : initial ≤ upper) :
    remainingSlack log initial ≤ (flags log).foldl flagStep upper := by
  induction log generalizing initial upper with
  | nil => exact le
  | cons x xs ih =>
    apply ih (slackStep initial x.event) (flagStep upper (replied x.event))
    cases ack : replied x.event with
    | true => simp [flagStep,slackStep,ack]
    | false =>
      simp [flagStep,slackStep,ack]
      split <;> omega

theorem flagWindow {s t : Damaged diff} {ops log bs} (run : UnifiedRun s ops log bs t)
    (start : Word) (initial : Nat) (bound : s.recovered.round.head.val ≤ start.val + initial) :
    t.recovered.round.head.val ≤ savedFloor start log + (flags log).foldl flagStep initial :=
  le_trans (headBound run start initial bound) (Nat.add_le_add_left (flagBound log _ _ le_rfl) _)

theorem rollbackDistance {s t : Damaged diff} {ops log bs} (run : UnifiedRun s ops log bs t)
    (m : Word) (initial : Nat) (bound : s.recovered.round.head.val ≤ m.val + initial)
    (floor : Word) (eq : floor.val = savedFloor m log) (front : List RawPull) (a : Gen)
    (accepted : (do let scan ← strictScan front; afterAcquire floor scan) =
      ok (.Ok (.Accepted a.1 a.2))) :
    t.recovered.round.head.val - a.1.val ≤ (flags log).foldl flagStep initial := by
  have upper := flagWindow run m initial bound
  rw [strictCut front []] at accepted
  have eligible := ((checkedIff _ _ _ a).mp ((acceptedIff floor _ _ a).mp accepted)).2.2
  omega

theorem flagRecovery {s t : Damaged diff} {ops log bs} (run : UnifiedRun s ops log bs t)
    (start : Word) (pos : 0 < start.val) (prior : start.val ≤ s.recovered.round.head.val)
    (initial : Nat) (bound : s.recovered.round.head.val ≤ start.val + initial)
    (zero : (flags log).foldl flagStep initial = 0) :
    ∃ m : Word, m.val = savedFloor start log ∧ ∀ front,
      ((¬ ∃ x ∈ front, pullFault x) → ∃ rest, PartialListing t.recovered front rest) →
      ∀ slots other, let answer := readSelected m (strictScan front) (atHead t.recovered slots other)
      answer = ok ([],none) ∨
      answer = ok ([roundGen diff t.recovered.round],some (raw (log.foldl advanceRead (readState s)).2.val)) := by
  obtain ⟨m,eq,safe⟩ := gapSafe run start pos prior
  refine ⟨m,eq,?_⟩
  intro front listing
  apply safe front listing
  right
  rintro ⟨g,_,ge,lt⟩
  have upper := flagWindow run start initial bound
  omega

theorem zeroExcludesStale {s t : Damaged diff} {ops log bs} (run : UnifiedRun s ops log bs t)
    (start floor : Word) (eq : floor.val = savedFloor start log)
    (initial : Nat) (bound : s.recovered.round.head.val ≤ start.val + initial)
    (zero : (flags log).foldl flagStep initial = 0) (front : List RawPull) :
    ¬ StalePick t.recovered front floor := by
  rintro ⟨a,_,ge,lt⟩
  have upper := flagWindow run start initial bound
  omega

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
