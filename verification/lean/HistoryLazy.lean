import HistoryCounts
import Sorting

namespace PersistCollectionsProofKernel.HistoryLazy
open Aeneas Aeneas.Std Result HistoryPins HistoryCounts
open Maintenance.Allocator.Mutation.Recursive.Planner.Sorting
open PersistCollections.BPlusTree.Cow.Sessions (Values)
open PersistCollections.BPlusTree.Cow.Sessions.MVCC
open PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection
open HistorySweep (Context Counts Prefix deleted)

-- The Sequence adapter represents each u64 by its natural value.
def order (pins : List Nat) (len : Std.Usize) :=
  sorting.sort (seq (byRel (α := Nat) (· ≤ ·))) pins len

theorem prepared (pins : List Nat) (len : Std.Usize) (size : len.val = pins.length) :
    ∃ ys, order pins len = ok ys ∧ ys.Perm pins ∧ ys.Pairwise (· ≤ ·) :=
  ordered (· ≤ ·) pins len size

theorem live (p : Slice K) (g : K) (sorted : (roots p).Pairwise (· ≤ ·))
    (room : p.val.length + 1 < 2 ^ UScalarTy.Usize.numBits) :
    ∃ out : Std.Usize, history_gc.pin_count p g = ok out ∧
      history_gc.pin_live p g = ok (decide (out.val ≠ 0)) := by
  obtain ⟨out,call,_,_⟩ := counted p g sorted room
  refine ⟨out,call,?_⟩
  simp [history_gc.pin_live,call]
  have eq : out = 0#usize ↔ out.val = 0 := ⟨fun h => congrArg UScalar.val h, by intro h; apply UScalar.eq_of_val_eq; exact h⟩
  simp only [bne]
  apply Bool.eq_iff_iff.mpr
  simp [eq]

-- Only the deleted candidates need to have been visited.
def Visited (p : Slice K) (ctx : Context) (events : List (Option K × K)) :=
  ∀ g size, (some g,size) ∈ events →
    history_gc.pin_live p g = ok (ctx.live g.val)

theorem lookups {p : Slice K} {ctx : Context} {events}
    (sorted : (roots p).Pairwise (· ≤ ·))
    (room : p.val.length + 1 < 2 ^ UScalarTy.Usize.numBits)
    (visited : Visited p ctx events) : Lookups p ctx events := by
  intro n gone
  obtain ⟨⟨gen,size⟩,mem,h⟩ := List.any_eq_true.mp gone
  cases gen with
  | none => simp at h
  | some g =>
    simp at h
    subst n
    obtain ⟨out,call,yes⟩ := live p g sorted room
    rw [visited g size mem] at yes
    exact ⟨g,out,rfl,call,by simpa using yes⟩

theorem endToEnd {xs pins o} (scan : Scan xs pins o)
    {p : Slice K} {b : K} (busyPin : (b,false) ∈ xs)
    (len : Std.Usize) (size : len.val = pins.length)
    (sortRun : order pins len = ok (roots p))
    (room : pins.length + 1 < 2 ^ UScalarTy.Usize.numBits)
    {ctx : Context} {c final : Counts} {events}
    (run : Prefix ctx c events final) (visited : Visited p ctx events)
    (log : List Segment) (s : Values) (t : Trace) (q : Query t) :
    HistoryValid s (((needed b.val (HistorySweep.remaining events log)).filter
      (intersects q)).map Segment.rows) t ↔
      Valid s (current s ((needed b.val log).map Segment.rows)) t := by
  obtain ⟨ys,done,perm,sorted⟩ := prepared pins len size
  rw [sortRun] at done
  have same : roots p = ys := by simpa using done
  subst ys
  rw [← perm.length_eq] at room
  simp only [roots,List.length_map] at room
  exact interrupted scan busyPin perm.symm sorted room run
    (lookups sorted room visited) log s t q

end PersistCollectionsProofKernel.HistoryLazy
