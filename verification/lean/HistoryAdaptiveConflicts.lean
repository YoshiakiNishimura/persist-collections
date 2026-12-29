import HistoryPlannedSweep
import HistoryPins

namespace PersistCollectionsProofKernel.HistoryAdaptiveConflicts
open Aeneas Aeneas.Std Result HistorySweep HistorySweepLoop HistoryPlannedSweep
open Maintenance.Allocator.Mutation.Recursive.HistoryGc
open HistoryRetention HistoryBarrierFeedback HistoryFeedback
open PersistCollections.BPlusTree.Cow.Sessions (Values)
open PersistCollections.BPlusTree.Cow.Sessions.MVCC
open PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection

-- Choose the protection strategy before observing any sweep or sync error.
-- All transactions below share the very same prefix, even on failed ticks.
theorem conflicts (old : Runtime) (valid : HistoryFeedback.Valid old.schedule)
    (o : Observation) (go : enabled (planned old o)) (now : K)
    {probes pins low} (scan : HistoryPins.Scan probes pins low)
    (ps : List Nat) (perm : pins.Perm ps) (chain : List Nat)
    (sorted : chain.Pairwise (· > ·)) :
    ∃ i, ∃ s : HistoryDecision.Settings,
      model (planned old o) old.control.1 old.control.2.1 =
        some (i,code (selected (planned old o))) ∧
      configuredPlan (planned old o) now = ok (s,ordered (selected (planned old o))) ∧
      s.current = now ∧
      ∀ (xs : List (Directory.Entry Unit)) syncErr,
      let cfg := context s (protect (mode i) now.val ps chain) ps.isEmpty
      ∃ events final, ∃ err : Option Unit, ∃ next : Runtime,
        Prefix cfg (0#u64,0#u64) events final ∧
        (events.map Prod.fst).Sublist (Directory.ids xs) ∧
        events.length ≤ budget (selected (planned old o)) ∧
        tick cfg xs old o syncErr = ok
          (match err with
           | some _ => (old,0)
           | none => match syncErr with
             | some _ => (old,1)
             | none => (next,1)) ∧
        next.control.1 = i ∧ HistoryFeedback.Valid next.schedule ∧
        next.schedule.1.val = (planned old o).files.val - events.length ∧
        ∀ g : K, (g,false) ∈ probes → ∀ log : List Segment,
          (∀ z ∈ log, g.val ≤ z.base → z.base ∈ chain) →
          ∀ (state : Values) (t : Trace) (q : Query t),
          HistoryValid state (((needed g.val (remaining events log)).filter
            (intersects q)).map Segment.rows) t ↔
          PersistCollections.BPlusTree.Cow.Sessions.MVCC.Valid state
            (current state ((needed g.val log).map Segment.rows)) t := by
  obtain ⟨i,choice⟩ := policyOf _ old.control.1 old.control.2.1 go
  obtain ⟨s,call,h,_,_,execute⟩ := plannedSweep old valid o go now
  refine ⟨i,s,choice,call,h,?_⟩
  intro xs syncErr
  obtain ⟨events,final,err,next,prior,sub,b,_,_,run,v,base,selectedMode⟩ :=
    execute (protect (mode i) now.val ps chain) ps.isEmpty xs syncErr
  rw [choice] at selectedMode
  refine ⟨events,final,err,next,prior,sub,b,run,
    (Prod.mk.inj (Option.some.inj selectedMode)).1.symm,v,base,?_⟩
  intro g busy log complete state t q
  exact HistoryPins.discovered_equivalent scan ps perm g busy prior (mode i) chain
    (by simp only [context,h]) sorted log complete state t q

end PersistCollectionsProofKernel.HistoryAdaptiveConflicts
