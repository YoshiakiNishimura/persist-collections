import HistoryDecision

namespace PersistCollectionsProofKernel.HistoryInPlace
open Aeneas Aeneas.Std Result HistoryPins HistoryCounts HistoryLazy HistoryDecision
open PersistCollections.BPlusTree.Cow.Sessions (Values)
open PersistCollections.BPlusTree.Cow.Sessions.MVCC
open PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection
open HistorySweep (Counts remaining)

-- The only contract used for the standard-library sort on u64.
structure OrderedPins (pins : List Nat) (p : Slice K) : Prop where
  permutation : (roots p).Perm pins
  ascending : (roots p).Pairwise (· ≤ ·)

variable {pins : List Nat} {p : Slice K}

theorem equivalent (h : OrderedPins pins p) (len : Std.Usize)
    (size : len.val = pins.length) : order pins len = ok (roots p) := by
  obtain ⟨ys,run,perm,sorted⟩ := prepared pins len size
  have same := List.Perm.eq_of_pairwise' sorted h.ascending (perm.trans h.permutation.symm)
  exact same ▸ run

theorem sameCount (h : OrderedPins pins p) (g : K)
    (room : pins.length + 1 < 2 ^ UScalarTy.Usize.numBits) :
    ∃ n, history_gc.pin_count p g = ok n ∧ n.val = references pins g.val := by
  rw [← h.permutation.length_eq] at room
  simp only [roots,List.length_map] at room
  obtain ⟨n,run,count,_⟩ := counted p g h.ascending room
  exact ⟨n,run,count.trans (h.permutation.filter (fun b => decide (b ≤ g.val))).length_eq⟩

theorem sweep {xs o} (scan : Scan xs pins o) (ordering : OrderedPins pins p)
    {b : K} (busyPin : (b,false) ∈ xs)
    (room : pins.length + 1 < 2 ^ UScalarTy.Usize.numBits)
    {s : Settings} {c final : Counts} {events} (run : Run p s c events final)
    (initial : c.1.val ≤ s.budget.val)
    (log : List Segment) (state : Values) (t : Trace) (q : Query t) :
    final.1.val = c.1.val + events.length ∧ final.1.val ≤ s.budget.val ∧
    final.2.val = min HistorySweep.limit (c.2.val + (events.map fun e => e.2.val).sum) ∧
    (HistoryValid state (((needed b.val (remaining events log)).filter
      (intersects q)).map Segment.rows) t ↔
      Valid state (current state ((needed b.val log).map Segment.rows)) t) := by
  have size : p.len.val = pins.length := by
    simpa [roots] using ordering.permutation.length_eq
  exact HistoryDecision.endToEnd scan busyPin p.len size (equivalent ordering _ size)
    room run initial log state t q

end PersistCollectionsProofKernel.HistoryInPlace
