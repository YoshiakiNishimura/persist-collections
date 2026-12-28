import HistoryLazy

namespace PersistCollectionsProofKernel.HistoryDecision
open Aeneas Aeneas.Std Result HistoryPins HistoryCounts HistoryLazy
open PersistCollections.BPlusTree.Cow.Sessions (Values)
open PersistCollections.BPlusTree.Cow.Sessions.MVCC
open PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection
open HistorySweep (Context Counts Prefix allowed remaining)

structure Settings where
  budget : K
  auto : Bool
  cut : K
  current : K

def context (p : Slice K) (s : Settings) : Context :=
  ⟨s.budget,s.auto,s.cut,s.current,protect .references s.current.val (roots p) [],p.val.isEmpty⟩

variable {p : Slice K} {s : Settings}

theorem observed (sorted : (roots p).Pairwise (· ≤ ·))
    (room : p.val.length + 1 < 2 ^ UScalarTy.Usize.numBits) (g : K) :
    history_gc.pin_live p g = ok ((context p s).live g.val) := by
  obtain ⟨out,call,h⟩ := live p g sorted room
  rw [protection sorted room call s.current.val []] at h
  exact h

theorem decision (sorted : (roots p).Pairwise (· ≤ ·))
    (room : p.val.length + 1 < 2 ^ UScalarTy.Usize.numBits) (g : Option K) :
    history_gc.pin_removable g p s.cut s.current = allowed (context p s) g := by
  have empty : core.slice.Slice.is_empty p = ok p.val.isEmpty := by
    simp [core.slice.Slice.is_empty]; cases p.val <;> simp
  cases g <;> simp only [history_gc.pin_removable,empty,observed (s := s) sorted room,
    bind_ok,allowed] <;> rfl

-- Successful unlinks alone populate the output. Halting also covers metadata
-- errors, exhausted input, and interruption before the next unlink.
inductive Run (p : Slice K) (s : Settings) : Counts → List (Option K × K) → Counts → Prop where
  | halt (c) : Run p s c [] c
  | skip {c rest final} (g ns)
      (go : history_gc.stop c.1 s.budget s.auto ns = ok false)
      (reject : history_gc.pin_removable g p s.cut s.current = ok false)
      (tail : Run p s c rest final) : Run p s c rest final
  | failed {c final} (g size ns)
      (go : history_gc.stop c.1 s.budget s.auto ns = ok false)
      (can : history_gc.pin_removable g p s.cut s.current = ok true)
      (err : history_gc.account c.1 c.2 size false = ok final) : Run p s c [] final
  | unlink {c next rest final} (g size ns)
      (go : history_gc.stop c.1 s.budget s.auto ns = ok false)
      (can : history_gc.pin_removable g p s.cut s.current = ok true)
      (done : history_gc.account c.1 c.2 size true = ok next)
      (tail : Run p s next rest final) : Run p s c ((g,size)::rest) final

theorem refineRun (sorted : (roots p).Pairwise (· ≤ ·))
    (room : p.val.length + 1 < 2 ^ UScalarTy.Usize.numBits)
    {c events final} (run : Run p s c events final) :
    Prefix (context p s) c events final := by
  induction run with
  | halt => exact .halt _
  | skip _ _ _ _ _ ih => exact ih
  | failed _ _ _ _ _ err =>
    rw [HistorySweep.failed] at err
    simp at err
    subst_vars
    exact .halt _
  | unlink g size ns go can done _ ih =>
    rw [decision sorted room] at can
    rw [HistorySweep.account_spec] at done
    simp at done
    subst_vars
    exact .unlink _ _ _ ns _ _ go can ih

theorem endToEnd {xs pins o} (scan : Scan xs pins o)
    {b : K} (busyPin : (b,false) ∈ xs)
    (len : Std.Usize) (size : len.val = pins.length)
    (sortRun : order pins len = ok (roots p))
    (room : pins.length + 1 < 2 ^ UScalarTy.Usize.numBits)
    {c final : Counts} {events} (run : Run p s c events final)
    (initial : c.1.val ≤ s.budget.val)
    (log : List Segment) (state : Values) (t : Trace) (q : Query t) :
    final.1.val = c.1.val + events.length ∧ final.1.val ≤ s.budget.val ∧
    final.2.val = min HistorySweep.limit (c.2.val + (events.map fun e => e.2.val).sum) ∧
    (HistoryValid state (((needed b.val (remaining events log)).filter
      (intersects q)).map Segment.rows) t ↔
      Valid state (current state ((needed b.val log).map Segment.rows)) t) := by
  obtain ⟨ys,done,perm,sorted⟩ := prepared pins len size
  rw [sortRun] at done
  have same : roots p = ys := by simpa using done
  subst ys
  have capacity := room
  rw [← perm.length_eq] at capacity
  simp only [roots,List.length_map] at capacity
  have prefixRun := refineRun sorted capacity run
  obtain ⟨total,bound,bytes⟩ := HistorySweep.totals prefixRun initial
  exact ⟨total,bound,bytes,HistoryLazy.endToEnd scan busyPin len size sortRun room
    prefixRun (fun g _ _ => observed sorted capacity g) log state t q⟩

end PersistCollectionsProofKernel.HistoryDecision
