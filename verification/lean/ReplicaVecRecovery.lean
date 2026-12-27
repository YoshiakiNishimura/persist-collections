import ReplicaVecOutput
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

theorem outputBound (allow : CanPush) (fuel : Nat) (bs : Bytes) (acc : SlotsOut) :
    (outcome allow fuel bs acc).2.rev.length ≤ acc.length + fuel := by
  induction fuel generalizing bs acc with
  | zero =>
    cases bs with
    | nil => simp [outcome]
    | cons b bs => simp only [outcome]; split <;> simp
  | succ k ih =>
    cases bs with
    | nil => simp [outcome]
    | cons b bs =>
      have next (tail : Bytes) (slot : Option Word) :
          (outcome allow k tail (slot::acc)).2.rev.length ≤ acc.length + (k+1) := by
        have h := ih tail (slot::acc)
        simp only [List.length_cons] at h
        omega
      simp only [outcome]
      repeat' first | apply next | split | simp

def deliver (r : Bool × State) : Result (Bool × Option SlotsOut) := do
  if fit : r.2.rev.length ≤ Usize.max then
    let v : Output := alloc.vec.Vec.from r.2.rev.reverse (by simpa using fit)
    let delivered ← replica.receipt_output r.1 v
    ok (r.2.failed, delivered.map (fun out => out.val))
  else ok (true,none)

theorem deliverEq (r : Bool × State) (fit : r.2.rev.length ≤ Usize.max) :
    deliver r = ok (r.2.failed,visible r) := by
  cases h : r.1 <;> simp [deliver,fit,replica.receipt_output,h,visible]

theorem bodyDelivery (allow : CanPush) (fuel : Std.Usize) (input : Input) :
    (do
      let r ← replica.receipt_body (vectorCursor allow) ⟨input.val,[],false⟩ fuel
      deliver r) =
    (do
      let r ← replica.receipt_body (sliceCursor allow) ⟨input.val,[],false⟩ fuel
      ok (r.2.failed,visible r)) := by
  rw [vectorLoop]
  have eq : replica.receipt_body (sliceCursor allow) ⟨input.val,[],false⟩ fuel =
      ok (outcome allow fuel.val input.val []) := by
    simp only [replica.receipt_body,sliceLoopEq _ _ _ _ input.property]
    exact executeEq _ fuel.val _ rfl _ input.property _
  rw [eq]
  simp
  refine deliverEq (outcome allow fuel.val input.val []) ?_
  have h := outputBound allow fuel.val input.val []
  simp at h
  exact h.trans (by scalar_tac)

def vectorDecode (allow : CanPush) (fuel : Std.Usize) (input : Input) :
    Result (Bool × Option SlotsOut) := do
  let checked ← replica.receipt_header input
  match checked with
  | none => ok (false,none)
  | some tail =>
    let r ← replica.receipt_body (vectorCursor allow) ⟨tail.val,[],false⟩ fuel
    deliver r

theorem vectorDecodeEq (allow : CanPush) (fuel : Std.Usize) (input : Input) :
    vectorDecode allow fuel input = decodeCursor allow fuel input.val := by
  rw [← sliceDecodeEq,vectorDecode,sliceDecode]
  congr 1
  funext tail
  cases tail with
  | none => rfl
  | some t => exact bodyDelivery allow fuel t

inductive OpenTrace where
  | allocation
  | invalidReceipt
  | scanned (trace : List Gen × Option Data)

def vectorOpen (allow : CanPush) (fuel : Std.Usize) (input : Input) (start : Word)
    (front : List RawPull) (reader : ImageReader) : Result OpenTrace := do
  let (failed,slots) ← vectorDecode allow fuel input
  if failed then ok .allocation else
    match slots with
    | none => ok .invalidReceipt
    | some xs =>
      let window ← checkedReplay (start,start) xs
      match window with
      | none => ok .invalidReceipt
      | some w =>
        let trace ← exactRead w.2 front reader
        ok (.scanned trace)

theorem vectorOpenCTL {s t : Damaged diff} {log} {disk : Input} (run : FileRun s t log disk.val)
    (start : Word) (exactStart : start.val = s.recovered.round.head.val)
    (fuel : Std.Usize) (allow : CanPush) :
    ∃ slots final, encode slots = disk.val ∧
      checkedReplay (start,start) slots = ok (some final) ∧
      AG (machine diff) (point t.recovered) (guarantee (machine diff) (version s.recovered)) ∧
      ∀ front, ((¬ ∃ x ∈ front, pullFault x) → ∃ rest, PartialListing t.recovered front rest) →
      ∀ images other,
      let result := vectorOpen allow fuel disk start front (atHead t.recovered images other)
      (result = ok .allocation ∧ ∃ acc x, allow acc x = false) ∨
      result = ok (if slots.length > fuel.val then .invalidReceipt else
        .scanned (if (¬ ∃ x ∈ front, pullFault x) ∧ observedDir front (roundGen diff t.recovered.round) ∧
          final.2.val = t.recovered.round.head.val then
          ([roundGen diff t.recovered.round],some (raw (log.foldl advanceRead (readState s)).2.val))
        else ([],none))) := by
  obtain ⟨slots,read,_,final,replay,_,_,ctl,opened⟩ := fileCTL run start exactStart
  refine ⟨slots,final,((canonical _ _ _).mp read).1,replay,ctl,?_⟩
  intro front listing images other
  dsimp only
  rw [vectorOpen,vectorDecodeEq]
  rcases cursorLaw allow fuel disk.val disk.property with normal|⟨fail,denied⟩
  · right
    have parsed := boundedRead fuel.val _ _ read id
    simp only [withDecoded,Option.map_id,id_eq] at parsed
    by_cases fits : slots.length ≤ fuel.val
    · rw [ite_eq_left fits] at parsed
      rw [normal,parsed]
      simp [replay,opened front listing images other,Nat.not_lt.mpr fits]
      split <;> simp
    · rw [ite_eq_right fits] at parsed
      simp [normal,parsed,Nat.lt_of_not_ge fits]
  · exact .inl ⟨by simp [fail],denied⟩

theorem vectorSuccess {s t : Damaged diff} {log} {disk : Input} (run : FileRun s t log disk.val)
    (start : Word) (exactStart : start.val = s.recovered.round.head.val)
    (fuel : Std.Usize) (budget : disk.val.length ≤ fuel.val)
    (front : List RawPull) (clean : ¬ ∃ x ∈ front, pullFault x)
    (listed : ∃ rest, PartialListing t.recovered front rest)
    (seen : observedDir front (roundGen diff t.recovered.round))
    (tight : ∀ slots final, encode slots = disk.val →
      checkedReplay (start,start) slots = ok (some final) →
      final.2.val = t.recovered.round.head.val)
    (images : Nat → ReplicaVote.Slots) (other : ImageReader) :
    vectorOpen (fun _ _ => true) fuel disk start front (atHead t.recovered images other) =
      ok (.scanned ([roundGen diff t.recovered.round],
        some (raw (log.foldl advanceRead (readState s)).2.val))) := by
  obtain ⟨slots,final,bytes,replay,_,all⟩ :=
    vectorOpenCTL run start exactStart fuel (fun _ _ => true)
  have size : slots.length ≤ fuel.val := by
    rw [← bytes] at budget
    have h := enough slots
    simp [encode] at budget
    omega
  rcases all front (fun _ => listed) images other with ⟨_,_,_,bad⟩|answer
  · contradiction
  · rw [ite_eq_right (Nat.not_lt.mpr size),ite_eq_left ⟨clean,seen,tight _ _ bytes replay⟩] at answer
    exact answer

theorem lastAck (xs : List (Option Word)) (g : Word) (w f : Window)
    (h : checkedReplay w (xs ++ [some g]) = ok (some f)) : f = (g,g) := by
  induction xs generalizing w with
  | nil =>
    simp [checkedReplay,replica.receipt_window] at h
    split at h <;> simp_all
  | cons x xs ih =>
    rw [List.cons_append,checkedReplay] at h
    split at h
    · cases eq : replica.receipt_window w x <;> simp [eq] at h
      exact ih _ h
    · simp at h

theorem vectorConfirmed {s t : Damaged diff} {log} {disk : Input} (run : FileRun s t log disk.val)
    (start : Word) (exactStart : start.val = s.recovered.round.head.val)
    (fuel : Std.Usize) (budget : disk.val.length ≤ fuel.val)
    (front : List RawPull) (clean : ¬ ∃ x ∈ front, pullFault x)
    (listed : ∃ rest, PartialListing t.recovered front rest)
    (seen : observedDir front (roundGen diff t.recovered.round))
    (closed : ∃ xs g, codec.decode disk.val = some (xs ++ [some g]))
    (images : Nat → ReplicaVote.Slots) (other : ImageReader) :
    vectorOpen (fun _ _ => true) fuel disk start front (atHead t.recovered images other) =
      ok (.scanned ([roundGen diff t.recovered.round],
        some (raw (log.foldl advanceRead (readState s)).2.val))) := by
  apply vectorSuccess run start exactStart fuel budget front clean listed seen
  intro slots final bytes replay
  obtain ⟨xs,g,h⟩ := closed
  obtain ⟨ys,read,_,f,hr,lo,hi,_⟩ := fileCTL run start exactStart
  have same : codec.decode disk.val = some slots := by
    apply (canonical _ _ _).mpr
    refine ⟨bytes,?_⟩
    rw [← bytes]
    have := enough slots
    simp [encode]
    omega
  rw [h] at same read
  cases Option.some.inj same
  cases Option.some.inj read
  rw [lastAck xs g _ _ replay]
  rw [lastAck xs g _ _ hr] at lo hi
  exact Nat.le_antisymm lo hi

def reservedDecode {E : Type} (reserve : Reservations E) (fuel : Std.Usize) (input : Input) :
    Result (Bool × Option SlotsOut) := do
  let checked ← replica.receipt_header input
  match checked with
  | none => ok (false,none)
  | some tail =>
    let r ← replica.receipt_body (reservedCursor reserve) ⟨tail.val,[],false⟩ fuel
    deliver r

def reservedOpen {E : Type} (reserve : Reservations E) (fuel : Std.Usize) (input : Input) (start : Word)
    (front : List RawPull) (reader : ImageReader) : Result OpenTrace := do
  let (failed,slots) ← reservedDecode reserve fuel input
  if failed then ok .allocation else
    match slots with
    | none => ok .invalidReceipt
    | some xs =>
      let window ← checkedReplay (start,start) xs
      match window with
      | none => ok .invalidReceipt
      | some w =>
        let trace ← exactRead w.2 front reader
        ok (.scanned trace)

theorem reservedOpenCTL {s t : Damaged diff} {log} {disk : Input} (run : FileRun s t log disk.val)
    (start : Word) (exactStart : start.val = s.recovered.round.head.val)
    (fuel : Std.Usize) {E : Type} (reserve : Reservations E) :
    ∃ slots final, encode slots = disk.val ∧
      checkedReplay (start,start) slots = ok (some final) ∧
      AG (machine diff) (point t.recovered) (guarantee (machine diff) (version s.recovered)) ∧
      ∀ front, ((¬ ∃ x ∈ front, pullFault x) → ∃ rest, PartialListing t.recovered front rest) →
      ∀ images other,
      let result := reservedOpen reserve fuel disk start front (atHead t.recovered images other)
      (result = ok .allocation ∧ ∃ acc x e, reserve acc x = .Err e) ∨
      result = ok (if slots.length > fuel.val then .invalidReceipt else
        .scanned (if (¬ ∃ x ∈ front, pullFault x) ∧ observedDir front (roundGen diff t.recovered.round) ∧
          final.2.val = t.recovered.round.head.val then
          ([roundGen diff t.recovered.round],some (raw (log.foldl advanceRead (readState s)).2.val))
        else ([],none))) := by
  have eq : reservedOpen reserve = vectorOpen (permissions reserve) := by
    unfold reservedOpen reservedDecode vectorOpen vectorDecode
    rw [reservedCursorEq]
  rw [eq]
  obtain ⟨slots,final,bytes,replay,ctl,all⟩ :=
    vectorOpenCTL run start exactStart fuel (permissions reserve)
  refine ⟨slots,final,bytes,replay,ctl,?_⟩
  intro front listing images other
  rcases all front listing images other with ⟨fail,acc,x,bad⟩|answer
  · left
    refine ⟨fail,acc,x,?_⟩
    unfold permissions at bad
    cases h : reserve acc x with
    | Ok _ => simp [h,granted] at bad
    | Err e => exact ⟨e,rfl⟩
  · exact .inr answer

end ReceiptWire
end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
