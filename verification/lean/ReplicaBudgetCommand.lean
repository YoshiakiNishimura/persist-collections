import ReplicaReceiptLimit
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

structure Budgets where
  initial : Std.Usize
  final : Std.Usize

def limited (old next : SlotsOut) (b : Std.Usize) (es : ByteWrite.Events) (c : SaveCut) :=
  if size : next.length ≤ Usize.max then boundedSave old (Slice.from next size) b es c
  else ok (false,some (encode old))

def admitted (next : SlotsOut) (b : Std.Usize) (es : ByteWrite.Events) :=
  if (encode next).length ≤ b.val then es else []

theorem limitEq (old next : SlotsOut) (b : Std.Usize) (es : ByteWrite.Events) (c : SaveCut) :
    limited old next b es c = guardedSave old next (admitted next b es) c := by
  unfold limited admitted
  split
  · rw [boundedRefines]; simp
  · rename_i large
    have over : ¬ (encode next).length ≤ b.val := by
      have := enough next
      have bound : b.val ≤ Usize.max := by scalar_tac
      simp [encode]
      omega
    simp [over,guardedEmpty]

theorem limitTotal (old next : SlotsOut) (b : Std.Usize) (es : ByteWrite.Events) (c : SaveCut) :
    ∃ ack disk, limited old next b es c = ok (ack,some disk) ∧
      (ack = true → disk = encode next) := by
  rw [limitEq]
  exact guardedTotal _ _ _ _

inductive BudgetCommand (t : Damaged diff) (disk : Bytes) (p : OpPolicy diff) (c : Cuts) (b : Budgets) :
    Damaged diff → Bytes → List PublicStep → Prop where
  | fault {xs bound} : p t = .fault xs bound →
      BudgetCommand t disk p c b (moreDamage t xs bound) disk []
  | refused {old after} : changing (p t) → codec.decode disk = some old →
      limited old (old ++ [none]) b.initial c.reserve c.before = ok (false,some after) →
      BudgetCommand t disk p c b t after []
  | attempted {old reserved x u ack after} : codec.decode disk = some old →
      limited old (old ++ [none]) b.initial c.reserve c.before = ok (true,some reserved) →
      UnifiedRun t [p] [x] [] u →
      limited (old ++ [none]) (old ++ [receiptInput x.reply]) b.final c.finish c.after =
        ok (ack,some after) →
      BudgetCommand t disk p c b u after [x]

theorem budgetTotal {s t : Damaged diff} {disk log} (run : FileRun s t log disk)
    (p : OpPolicy diff) (c : Cuts) (b : Budgets) :
    ∃ u after rows, BudgetCommand t disk p c b u after rows := by
  obtain ⟨old,read,_⟩ := recoverFile run
  by_cases update : changing (p t)
  · obtain ⟨held,reserved,save,_⟩ := limitTotal old (old ++ [none]) b.initial c.reserve c.before
    cases held with
    | false => exact ⟨_,_,_,.refused update read save⟩
    | true =>
      have one : ∃ x u, UnifiedRun t [p] [x] [] u := by
        cases cmd : p t with
        | write a =>
          obtain ⟨e,u,h⟩ := damageTotal t a
          exact ⟨_,_,.write cmd h .nil⟩
        | repair a =>
          obtain ⟨e,u,h⟩ := repairCarryTotal t a
          exact ⟨_,_,.repair cmd h .nil⟩
        | fault => simp [cmd,changing] at update
      obtain ⟨x,u,step⟩ := one
      obtain ⟨_,_,finish,_⟩ := limitTotal (old ++ [none]) (old ++ [receiptInput x.reply])
        b.final c.finish c.after
      exact ⟨_,_,_,.attempted read save step finish⟩
  · cases cmd : p t with
    | fault xs bound => exact ⟨_,_,_,.fault cmd⟩
    | _ => simp [cmd,changing] at update

theorem admittedCases (next : SlotsOut) (b : Std.Usize) (es : ByteWrite.Events) :
    admitted next b es = es ∨ admitted next b es = [] := by
  unfold admitted; split <;> simp

theorem budgetRefines {t u : Damaged diff} {disk p c b after rows}
    (cmd : BudgetCommand t disk p c b u after rows) :
    ∃ es fs, (es = c.reserve ∨ es = []) ∧ (fs = c.finish ∨ fs = []) ∧
      Command t disk p {c with reserve := es, finish := fs} u after rows := by
  cases cmd with
  | fault h => exact ⟨[],[],.inr rfl,.inr rfl,.fault h⟩
  | refused update read save =>
    rw [limitEq] at save
    exact ⟨_,[],admittedCases _ b.initial c.reserve,.inr rfl,.refused update read save⟩
  | attempted read save step finish =>
    rw [limitEq] at save finish
    exact ⟨_,_,admittedCases _ b.initial c.reserve,admittedCases _ b.final c.finish,.attempted read save step finish⟩

theorem overLimit (old next : SlotsOut) (b : Std.Usize) (es : ByteWrite.Events) (c : SaveCut)
    (over : b.val < (encode next).length) :
    limited old next b es c = ok (false,some (encode old)) := by
  simp [limitEq,admitted,Nat.not_le.mpr over,guardedEmpty]

theorem budgetSound {s t u : Damaged diff} {log disk p c b after rows}
    (run : FileRun s t log disk) (cmd : BudgetCommand t disk p c b u after rows) :
    FileRun s u (log ++ rows) after := by
  obtain ⟨_,_,_,_,step⟩ := budgetRefines cmd
  exact commandSound run step

abbrev BudgetScript (d : Bool) := List (OpPolicy d × Cuts × Budgets)

inductive BudgetRun : Damaged diff → Bytes → BudgetScript diff → Damaged diff → Bytes →
    List PublicStep → Prop where
  | nil {s disk} : BudgetRun s disk [] s disk []
  | cons {s disk p c b t part rows rest u after log} : BudgetCommand s disk p c b t part rows →
      BudgetRun t part rest u after log →
      BudgetRun s disk ((p,c,b)::rest) u after (rows ++ log)

theorem budgetRunTotal {s t : Damaged diff} {disk log} (run : FileRun s t log disk)
    (script : BudgetScript diff) :
    ∃ u after rows, BudgetRun t disk script u after rows := by
  induction script generalizing t disk log with
  | nil => exact ⟨_,_,_,.nil⟩
  | cons pc rest ih =>
    obtain ⟨u,part,rows,cmd⟩ := budgetTotal run pc.1 pc.2.1 pc.2.2
    obtain ⟨_,_,_,tail⟩ := ih (budgetSound run cmd)
    exact ⟨_,_,_,.cons cmd tail⟩

theorem budgetRunRefines {s u : Damaged diff} {disk script after rows}
    (run : BudgetRun s disk script u after rows) :
    ∃ filtered, Commands s disk filtered u after rows ∧
      filtered.map (fun pc => (pc.1,pc.2.before,pc.2.after)) =
      script.map (fun pc => (pc.1,pc.2.1.before,pc.2.1.after)) := by
  induction run with
  | nil => exact ⟨[],.nil,rfl⟩
  | cons cmd _ ih =>
    obtain ⟨_,_,_,_,step⟩ := budgetRefines cmd
    obtain ⟨_,tail,eq⟩ := ih
    exact ⟨_,.cons step tail,by simp [eq]⟩

theorem budgetSplit {s u : Damaged diff} {disk after rows}
    (pre rest : BudgetScript diff) (cmds : BudgetRun s disk (pre ++ rest) u after rows) :
    ∃ t part log more, BudgetRun s disk pre t part log ∧ BudgetRun t part rest u after more ∧
      rows = log ++ more := by
  induction pre generalizing s disk rows with
  | nil => exact ⟨_,_,_,_,.nil,cmds,rfl⟩
  | cons pc pre ih =>
    cases cmds with
    | cons cmd tail =>
      obtain ⟨t,part,log,more,head,suffix,eq⟩ := ih tail
      exact ⟨_,_,_,_,.cons cmd head,suffix,by simp [eq]⟩

theorem budgetPrefixCTL {s u : Damaged diff} {after rows}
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
      checkedReplay (start,start) slots = ok (some final) ∧
      AG (machine diff) (point t.recovered) (guarantee (machine diff) (version s.recovered)) ∧
      ∀ front, ((¬ ∃ x ∈ front, pullFault x) → ∃ rest, PartialListing t.recovered front rest) →
      ∀ images other,
      let result := reservedOpen reserve fuel out.slice start front (atHead t.recovered images other)
      (result = ok .allocation ∧ ∃ pre x rest e, slots = pre ++ x :: rest ∧
        encode (pre ++ x :: rest) = disk.val ∧
        pre.length < fuel.val ∧ reserve pre.reverse x = .Err e ∧
        grantedPath (permissions reserve) [] pre) ∨
      result = ok (if slots.length > fuel.val then .invalidReceipt else
        .scanned (if (¬ ∃ x ∈ front, pullFault x) ∧ observedDir front (roundGen diff t.recovered.round) ∧
          final.2.val = t.recovered.round.head.val then
          ([roundGen diff t.recovered.round],some (raw (log.foldl advanceRead (readState s)).2.val))
        else ([],none))) := by
  obtain ⟨t,part,log,more,head,suffix,eq⟩ := budgetSplit pre rest cmds
  obtain ⟨_,trace,_⟩ := budgetRunRefines head
  obtain ⟨run,fit⟩ := commandsSound .start trace (by simp [encode,body]; scalar_tac)
  let disk := Slice.from part fit
  have same : disk.val = part := by simp [disk]
  have valid : FileRun s t log disk.val := by rw [same]; simpa using run
  exact ⟨t,disk,log,more,by rw [same]; exact head,by rw [same]; exact suffix,eq,
    encodedOpenCTL valid start exactStart fuel reserve⟩


theorem refusedReservation {t u : Damaged diff} {disk p c b after rows old}
    (cmd : BudgetCommand t disk p c b u after rows)
    (update : changing (p t)) (read : codec.decode disk = some old)
    (over : b.initial.val < (encode (old ++ [none])).length) :
    t = u ∧ after = disk ∧ rows = [] := by
  cases cmd with
  | fault h => simp [h,changing] at update
  | refused _ prior save =>
    rw [read] at prior
    cases Option.some.inj prior
    rw [overLimit _ _ _ _ _ over] at save
    simp [((canonical _ _ _).mp read).1] at save
    simp [save]
  | attempted prior save _ _ =>
    rw [read] at prior
    cases Option.some.inj prior
    rw [overLimit _ _ _ _ _ over] at save
    simp at save

theorem refusedCompletion {t u : Damaged diff} {disk p c b after x old}
    (cmd : BudgetCommand t disk p c b u after [x])
    (read : codec.decode disk = some old)
    (over : b.final.val < (encode (old ++ [receiptInput x.reply])).length) :
    UnifiedRun t [p] [x] [] u ∧ after = encode (old ++ [none]) := by
  cases cmd with
  | attempted prior _ step finish =>
    rw [read] at prior
    cases Option.some.inj prior
    rw [overLimit _ _ _ _ _ over] at finish
    simp at finish
    exact ⟨step,finish.2.symm⟩

end ReceiptWire
end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
