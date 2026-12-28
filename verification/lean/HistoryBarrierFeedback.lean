import HistoryFeedback
import HistoryBarrier

namespace PersistCollectionsProofKernel.HistoryBarrierFeedback
open Aeneas Aeneas.Std Result HistorySweep HistorySweepLoop HistoryBarrier HistoryFeedback
open Maintenance.Allocator.Mutation.Recursive.HistoryGc
open Maintenance.Allocator.Mutation.Recursive.ReplicaCost (cap)

-- The supplied observation contributes the pre-sweep sample and elapsed
-- time only. Its removal field is overwritten by the successful loop result.
def tick (cfg : Context) (xs : List (Directory.Entry Unit))
    (old : Runtime) (o : Observation) (syncErr : Option Unit) := do
  let (r,_) ← history_gc.sweep Directory.files (Directory.source cfg) xs cfg.budget cfg.auto
  let (out,calls) ← history_gc.finish_sweep (countedSync syncErr) r 0
  let event := match out with
    | .Err _ => Event.failed
    | .Ok stats => Event.success {o with removed := stats.1}
  let next ← advance old event
  ok (next,calls)

theorem measured (cfg : Context) (xs : List (Directory.Entry Unit))
    (old : Runtime) (valid : Valid old.schedule) (o : Observation) (syncErr : Option Unit) :
    ∃ events final, ∃ err : Option Unit, ∃ next : Runtime, ∃ plan,
      Prefix cfg (0#u64,0#u64) events final ∧
      (events.map Prod.fst).Sublist (Directory.ids xs) ∧
      final.1.val ≤ cfg.budget.val ∧
      (∀ g, cfg.live g = true → deleted events g = false) ∧
      tick cfg xs old o syncErr = ok
        (match err with
         | some _ => (old,0)
         | none => match syncErr with
           | some _ => (old,1)
           | none => (next,1)) ∧
      Valid next.schedule ∧
      next.schedule.1.val = (planned old o).files.val - final.1.val ∧
      decision plan = model (planned old o) old.control.1 old.control.2.1 ∧
      next.control = plan.1 ∧
      (plan.2 = none → next.schedule.2.2 = old.schedule.2.2) ∧
      ∀ i, history_gc.observe (old.costs i)
        (decide ((measurement old {o with removed := final.1} plan).sampled = some i))
        (cap (o.elapsed.val / 1000)) (planned old o).files = ok (next.costs i) := by
  obtain ⟨rest,events,final,err,run,sub,prior,_,bound,_,safe⟩ :=
    verified Directory.files (Directory.source cfg) cfg Directory.ids (Directory.adapter cfg) xs
  obtain ⟨next,plan,done,v,base,choice,ctrl,budget,costs⟩ :=
    completed old valid {o with removed := final.1}
  refine ⟨events,final,err,next,plan,prior,sub,bound,safe,?_,v,base,choice,ctrl,budget,costs⟩
  cases err <;> cases syncErr <;>
    simp [tick,run,answer,history_gc.finish_sweep,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      countedSync,HistoryFeedback.advance,history_gc.publish,done]

end PersistCollectionsProofKernel.HistoryBarrierFeedback
