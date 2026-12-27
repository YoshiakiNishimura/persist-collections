import ReplicaBudgetCommand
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

namespace ReceiptWire
open Planner (limit bound)

theorem replayLoop (xs : List (Option Word)) (s : SlotSlice) (eq : s.val = xs) (w : Window) :
    replica.replay_receipts_loop s w = checkedReplay w xs := by
  induction xs generalizing s w with
  | nil =>
    unfold replica.replay_receipts_loop
    rw [loop]
    simp [replica.replay_receipts_loop.body,core.slice.Slice.is_empty,eq,checkedReplay]
  | cons x xs ih =>
    have tail : (s.drop 1#usize).val = xs := by simp [eq]
    rcases w with ⟨lo,hi⟩
    unfold replica.replay_receipts_loop
    rw [loop]
    cases x with
    | none =>
      have step : replica.replay_receipts_loop.body s (lo,hi) =
          ok (.cont (s.drop 1#usize,lo,core.num.U64.saturating_add hi 1#u64)) := by
        simp [replica.replay_receipts_loop.body,core.slice.Slice.is_empty,eq,Slice.index_usize,
          core.slice.index.SliceIndexRangeFromUsizeSlice.index,replica.receipt_window,lift]
      simp [step,checkedReplay,plausible,replica.receipt_window,lift]
      exact ih _ tail (lo,core.num.U64.saturating_add hi 1#u64)
    | some g =>
      have step : replica.replay_receipts_loop.body s (lo,hi) =
          if lo.val < g.val ∧ g.val ≤ (core.num.U64.saturating_add hi 1#u64).val then ok (.cont (s.drop 1#usize,g,g))
          else ok (.done none) := by
        simp [replica.replay_receipts_loop.body,core.slice.Slice.is_empty,eq,Slice.index_usize,
          core.slice.index.SliceIndexRangeFromUsizeSlice.index,replica.receipt_window,lift]
        split_ifs <;> first | rfl | omega
      rw [checkedReplay]
      by_cases valid : plausible (lo,hi) (some g)
      · rw [ite_eq_left valid]
        simp [plausible] at valid
        simp [step,valid,replica.receipt_window]
        exact ih _ tail (g,g)
      · rw [ite_eq_right valid]
        simp only [plausible] at valid
        simp [step,valid]

theorem replayExact (s : SlotSlice) (start : Word) :
    replica.replay_receipts start s =
      if start = 0#u64 then ok none else checkedReplay (start,start) s.val := by
  unfold replica.replay_receipts
  rw [replayLoop _ _ rfl]

def replaySlots (start : Word) (xs : SlotsOut) :=
  if fit : xs.length ≤ Usize.max then
    replica.replay_receipts start (Slice.from xs fit)
  else ok none

theorem replaySlotsEq (start : Word) (pos : start ≠ 0#u64) (xs : SlotsOut)
    (fit : xs.length ≤ Usize.max) :
    replaySlots start xs = checkedReplay (start,start) xs := by
  simp [replaySlots,fit,replayExact,pos]

def replayedOpen {E : Type} (reserve : Reservations E) (fuel : Std.Usize) (input : Input) (start : Word)
    (front : List RawPull) (reader : ImageReader) : Result OpenTrace := do
  let (failed,slots) ← reservedDecode reserve fuel input
  if failed then ok .allocation else
    match slots with
    | none => ok .invalidReceipt
    | some xs =>
      let window ← replaySlots start xs
      match window with
      | none => ok .invalidReceipt
      | some w =>
        let trace ← exactRead w.2 front reader
        ok (.scanned trace)

theorem replayedOpenEq {E : Type} (reserve : Reservations E) (fuel : Std.Usize)
    (input : Input) (start : Word) (pos : start ≠ 0#u64) (front : List RawPull) (reader : ImageReader) :
    replayedOpen reserve fuel input start front reader =
      reservedOpen reserve fuel input start front reader := by
  have eq : reservedDecode reserve = vectorDecode (permissions reserve) := by
    unfold reservedDecode vectorDecode
    rw [reservedCursorEq]
  unfold replayedOpen reservedOpen
  rw [eq,vectorDecodeEq]
  rcases cursorLaw (permissions reserve) fuel input.val input.property with normal|⟨fail,_⟩
  · rw [normal]
    cases parsed : decode fuel.val input.val with
    | none => simp
    | some xs =>
      have fit := ((canonical _ _ _).mp parsed).2
      have size : xs.length ≤ Usize.max := fit.trans (by scalar_tac)
      simp [replaySlotsEq start pos xs size]
      rfl
  · simp [fail]

theorem replayPrefixCTL {s u : Damaged diff} {after rows}
    (pre rest : BudgetScript diff) (cmds : BudgetRun s (encode []) (pre ++ rest) u after rows)
    (start : Word) (exactStart : start.val = s.recovered.round.head.val)
    (fuel : Std.Usize) {E : Type} (reserve : Reservations E) :
    ∃ t, ∃ disk : Input, ∃ log more,
      BudgetRun s (encode []) pre t disk.val log ∧ BudgetRun t disk.val rest u after more ∧
      rows = log ++ more ∧
    ∃ input : SlotSlice, ∃ out, replica.encode_receipts input = ok out ∧ out.val = disk.val ∧
      JointRun s t log input.val .idle ∧ ∃ final,
      let slots := input.val
      encode slots = disk.val ∧
      replica.replay_receipts start input = ok (some final) ∧
      AG (machine diff) (point t.recovered) (guarantee (machine diff) (version s.recovered)) ∧
      ∀ front, ((¬ ∃ x ∈ front, pullFault x) → ∃ rest, PartialListing t.recovered front rest) →
      ∀ images other,
      let result := replayedOpen reserve fuel out.slice start front (atHead t.recovered images other)
      (result = ok .allocation ∧ ∃ pre x rest e, slots = pre ++ x :: rest ∧
        encode (pre ++ x :: rest) = disk.val ∧
        pre.length < fuel.val ∧ reserve pre.reverse x = .Err e ∧
        grantedPath (permissions reserve) [] pre) ∨
      result = ok (if slots.length > fuel.val then .invalidReceipt else
        .scanned (if (¬ ∃ x ∈ front, pullFault x) ∧ observedDir front (roundGen diff t.recovered.round) ∧
          final.2.val = t.recovered.round.head.val then
          ([roundGen diff t.recovered.round],some (raw (log.foldl advanceRead (readState s)).2.val))
        else ([],none))) := by
  obtain ⟨t,disk,log,more,head,suffix,eq,input,out,write,same,run,final,bytes,check,ctl,ans⟩ :=
    budgetPrefixCTL pre rest cmds start exactStart fuel reserve
  have pos : start ≠ 0#u64 := by
    have h := (jointCTL run start exactStart).1
    scalar_tac
  refine ⟨t,disk,log,more,head,suffix,eq,input,out,write,same,run,final,bytes,?_,ctl,?_⟩
  · simpa [replayExact,pos] using check
  · intro front listing images other
    dsimp only
    rw [replayedOpenEq _ _ _ _ pos]
    exact ans front listing images other

end ReceiptWire
end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
