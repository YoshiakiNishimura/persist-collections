import ReplicaVecRecovery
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
abbrev Encoded := alloc.vec.Vec Std.U8

theorem emit (v : Encoded) (b : Std.U8) (fit : v.val.length < Usize.max) :
    ∃ w, v.push b = ok w ∧ w.val = v.val ++ [b] := by
  have h := alloc.vec.Vec.push_spec v b fit
  cases e : v.push b <;> simp_all

theorem emitWord (k : Nat) (i : Std.Usize) (eq : i.val = k) (v : Encoded) (n : Word)
    (fit : v.val.length + k ≤ Usize.max) :
    ∃ w, replica.write_receipt_word_loop v n i = ok w ∧ w.val = v.val ++ digitsLE k n.val := by
  induction k generalizing i v n with
  | zero =>
    refine ⟨v,?_,by simp [digitsLE]⟩
    unfold replica.write_receipt_word_loop
    rw [loop]
    have z : i = 0#usize := by scalar_tac
    simp [replica.write_receipt_word_loop.body,z]
  | succ k ih =>
    obtain ⟨b,h,splitEq,lo,hi⟩ := splitExact n
    obtain ⟨u,push,bytes⟩ := emit v b (by omega)
    obtain ⟨j,dec,stepEq⟩ := decExists i (by omega)
    obtain ⟨w,recEq,val⟩ := ih j (by omega) u h (by simp [bytes]; omega)
    have low : b = UScalar.ofNatCore (n.val%256) (Nat.mod_lt _ (by decide : 0 < 256)) :=
      UScalar.eq_of_val_eq lo
    refine ⟨w,?_,by simp [val,bytes,digitsLE,low,hi]⟩
    have pos : i > 0#usize := by scalar_tac
    have step : replica.write_receipt_word_loop.body v n i = ok (.cont (u,h,j)) := by
      simp [replica.write_receipt_word_loop.body,pos,splitEq,push,dec]
    unfold replica.write_receipt_word_loop
    rw [loop]
    simp [step]
    exact recEq

abbrev SlotSlice := Slice (Option Word)

theorem emitSlots (xs : List (Option Word)) (s : SlotSlice) (eq : s.val = xs)
    (v : Encoded) (fit : v.val.length + (body xs).length ≤ Usize.max) :
    ∃ w, replica.encode_receipts_loop s v = ok w ∧ w.val ++ [255#u8] = v.val ++ body xs := by
  induction xs generalizing s v with
  | nil =>
    refine ⟨v,?_,rfl⟩
    unfold replica.encode_receipts_loop
    rw [loop]
    simp [replica.encode_receipts_loop.body,core.slice.Slice.is_empty,eq]
  | cons x xs ih =>
    have tail : (s.drop 1#usize).val = xs := by simp [eq]
    have advance : ∃ u, replica.encode_receipts_loop.body s v = ok (.cont (s.drop 1#usize,u)) ∧
        u.val ++ body xs = v.val ++ body (x::xs) := by
      cases x with
      | none =>
        obtain ⟨u,push,data⟩ := emit v 0#u8 (by simp [body] at fit; omega)
        refine ⟨u,?_,by simp [data,body]⟩
        simp [replica.encode_receipts_loop.body,core.slice.Slice.is_empty,eq,Slice.index_usize,
          core.slice.index.SliceIndexRangeFromUsizeSlice.index,push]
      | some n =>
        simp [body,digitLength] at fit
        obtain ⟨a,push,data⟩ := emit v 1#u8 (by omega)
        obtain ⟨u,word,bytes⟩ := emitWord 8 8#usize rfl a n (by simp [data]; omega)
        refine ⟨u,?_,by simp [bytes,data,body]⟩
        simp [replica.encode_receipts_loop.body,core.slice.Slice.is_empty,eq,Slice.index_usize,
          core.slice.index.SliceIndexRangeFromUsizeSlice.index,push,replica.write_receipt_word,word]
    obtain ⟨u,step,data⟩ := advance
    have room := congrArg List.length data
    simp only [List.length_append] at room
    obtain ⟨w,recEq,val⟩ := ih _ tail u (by omega)
    refine ⟨w,?_,val.trans data⟩
    unfold replica.encode_receipts_loop
    rw [loop]
    simp [step]
    exact recEq

theorem encodeExact (s : SlotSlice) (fit : (encode s.val).length ≤ Usize.max) :
    ∃ w, replica.encode_receipts s = ok w ∧ w.val = encode s.val := by
  obtain ⟨a,h1,v1⟩ := emit (alloc.vec.Vec.new Std.U8) 82#u8 (by simp; scalar_tac)
  obtain ⟨b,h2,v2⟩ := emit a 1#u8 (by simp [v1]; scalar_tac)
  obtain ⟨c,h3,v3⟩ := emitSlots s.val s rfl b (by simp [v2,v1]; simp [encode] at fit; omega)
  have data : c.val ++ [255#u8] = encode s.val := by simp [v3,v2,v1,encode]
  have size := congrArg List.length data
  simp only [List.length_append,List.length_cons,List.length_nil] at size
  obtain ⟨w,h4,v4⟩ := emit c 255#u8 (by omega)
  exact ⟨w,by simp [replica.encode_receipts,h1,h2,h3,h4],v4.trans data⟩

theorem receiptRoundtrip (s : SlotSlice) (fit : (encode s.val).length ≤ Usize.max)
    (fuel : Std.Usize) (budget : s.val.length ≤ fuel.val)
    {E : Type} (reserve : Reservations E) (path : grantedPath (permissions reserve) [] s.val) :
    ∃ w, replica.encode_receipts s = ok w ∧
      reservedDecode reserve fuel w.slice = ok (false,some s.val) := by
  obtain ⟨w,h,bytes⟩ := encodeExact s fit
  refine ⟨w,h,?_⟩
  rw [localDecode reserve fuel _ s.val bytes.symm path,vectorDecodeEq]
  exact (cursorCanonical fuel w.val w.property s.val).mpr ⟨bytes.symm,budget⟩

theorem encodedHistory {s t : Damaged diff} {log} {disk : Input} (run : FileRun s t log disk.val) :
    ∃ slots : SlotSlice, ∃ w, replica.encode_receipts slots = ok w ∧ w.val = disk.val ∧ encode slots.val = disk.val ∧
      JointRun s t log slots.val .idle := by
  obtain ⟨xs,read,joint⟩ := recoverFile run
  obtain ⟨bytes,size⟩ := (canonical _ _ _).mp read
  let slots := Slice.from xs (size.trans disk.property)
  have same : encode slots.val = disk.val := by simpa [slots] using bytes
  obtain ⟨w,h,data⟩ := encodeExact slots (by rw [same]; exact disk.property)
  exact ⟨slots,w,h,data.trans same,same,by simpa [slots] using joint⟩

theorem encodedOpenCTL {s t : Damaged diff} {log} {disk : Input} (run : FileRun s t log disk.val)
    (start : Word) (exactStart : start.val = s.recovered.round.head.val)
    (fuel : Std.Usize) {E : Type} (reserve : Reservations E) :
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
  obtain ⟨input,out,write,same,exactBytes,joint⟩ := encodedHistory run
  obtain ⟨slots,final,bytes,replay,ctl,answer⟩ := reservedOpenCTL run start exactStart fuel reserve
  have diskEq : out.slice = disk := by
    apply Slice.ext
    exact same
  have unique : ∀ xs, encode xs = disk.val → codec.decode disk.val = some xs := by
    intro xs eq
    apply (canonical _ _ _).mpr
    refine ⟨eq,?_⟩
    rw [← eq]
    have := enough xs
    simp [encode]
    omega
  have agree := Option.some.inj ((unique _ exactBytes).symm.trans (unique _ bytes))
  subst slots
  refine ⟨input,out,write,same,joint,final,exactBytes,replay,ctl,?_⟩
  rw [diskEq]
  exact answer

theorem bodyPrefixFree (xs ys : SlotsOut) (tail : Bytes) (eq : body xs ++ tail = body ys) :
    tail = [] := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => simpa [body] using eq
    | cons y ys => cases y <;> simp [body] at eq
  | cons x xs ih =>
    cases ys with
    | nil => cases x <;> simp [body] at eq
    | cons y ys =>
      cases x <;> cases y <;> simp [body] at eq
      · exact ih ys eq
      · apply ih ys
        have h := congrArg (List.drop 8) eq
        simpa [List.drop_append,digitLength] using h

theorem tornDecode (s : SlotSlice) (w : Encoded) (write : replica.encode_receipts s = ok w)
    (fit : (encode s.val).length ≤ Usize.max)
    (disk : Input) (tail : Bytes) (cut : disk.val ++ tail = w.val) (short : tail ≠ [])
    (fuel : Std.Usize) {E : Type} (reserve : Reservations E) :
    ∃ failed, reservedDecode reserve fuel disk = ok (failed,none) := by
  obtain ⟨out,h,bytes⟩ := encodeExact s fit
  rw [write] at h
  simp at h
  subst out
  have reject : decode fuel.val disk.val = none := by
    cases eq : decode fuel.val disk.val with
    | none => rfl
    | some xs =>
      obtain ⟨same,_⟩ := (canonical _ _ _).mp eq
      rw [← same,bytes] at cut
      exact False.elim (short (bodyPrefixFree xs s.val tail (by simpa [encode] using cut)))
  have eq : reservedDecode reserve = vectorDecode (permissions reserve) := by
    unfold reservedDecode vectorDecode
    rw [reservedCursorEq]
  rw [eq,vectorDecodeEq]
  rcases cursorLaw (permissions reserve) fuel disk.val disk.property with normal|⟨fail,_⟩
  · exact ⟨false,by rw [normal,reject]⟩
  · exact ⟨true,fail⟩

theorem tornOpen {s t : Damaged diff} {log} {disk : Input} (run : FileRun s t log disk.val)
    (fragment : Input) (tail : Bytes) (cut : fragment.val ++ tail = disk.val) (short : tail ≠ [])
    (fuel : Std.Usize) {E : Type} (reserve : Reservations E) :
    ∃ failed, reservedDecode reserve fuel fragment = ok (failed,none) ∧
      ∀ start front reader, reservedOpen reserve fuel fragment start front reader =
        ok (if failed then .allocation else .invalidReceipt) := by
  obtain ⟨slots,out,write,same,bytes,_⟩ := encodedHistory run
  obtain ⟨failed,deny⟩ := tornDecode slots out write (by rw [bytes]; exact disk.property)
    fragment tail (cut.trans same.symm) short fuel reserve
  refine ⟨failed,deny,?_⟩
  intro start front reader
  cases failed <;> simp [reservedOpen,deny]

end ReceiptWire
end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
