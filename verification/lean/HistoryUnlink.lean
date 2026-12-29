import HistorySweep

namespace PersistCollectionsProofKernel.HistoryUnlink
open Aeneas Aeneas.Std Result HistorySweep
variable {C E : Type} {ops : history_gc.Candidate C E} {entry : C} {size : K} {e : E}

-- Same locked directory and canonical name: the adapter must preserve
-- both observations, including errors. The kernel then accounts identically.
theorem relativeUnlink (c : Counts) (relative : history_gc.Candidate C E)
    (stat : relative.size entry = ops.size entry)
    (remove : relative.remove entry = ops.remove entry) :
    history_gc.unlink relative entry c.1 c.2 = history_gc.unlink ops entry c.1 c.2 := by
  simp only [history_gc.unlink, stat, remove]

theorem metadataError (c : Counts) (failed : ops.size entry = ok (.Err e)) :
    history_gc.unlink ops entry c.1 c.2 = ok (.Err e) := by
  rw [history_gc.unlink,failed,bind_ok]
  simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem unlinkError (c : Counts) (measured : ops.size entry = ok (.Ok size))
    (failed : ops.remove entry = ok (.Err e)) :
    history_gc.unlink ops entry c.1 c.2 = ok (.Err e) := by
  simp [history_gc.unlink,measured,failed,core.result.Result.Insts.CoreOpsTry.branch]
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem success (c : Counts) (measured : ops.size entry = ok (.Ok size))
    (removed : ops.remove entry = ok (.Ok ())) :
    history_gc.unlink ops entry c.1 c.2 = ok (.Ok (add c size)) := by
  simp [history_gc.unlink,measured,removed,core.result.Result.Insts.CoreOpsTry.branch,
    account_spec c size]

-- An observed outcome includes the fresh size, never the planner's estimate.
inductive Outcome (ops : history_gc.Candidate C E) (entry : C) :
    core.result.Result K E → Prop where
  | stat (h : ops.size entry = ok (.Err err)) : Outcome ops entry (.Err err)
  | remove (m : ops.size entry = ok (.Ok n)) (h : ops.remove entry = ok (.Err err)) :
      Outcome ops entry (.Err err)
  | deleted (m : ops.size entry = ok (.Ok n)) (h : ops.remove entry = ok (.Ok ())) :
      Outcome ops entry (.Ok n)

-- Only entries that have passed the time, budget and protection gates.
-- The error branch is terminal and keeps the previous successful prefix.
inductive Trace (ops : history_gc.Candidate C E) (ctx : Context) :
    Counts → List (Option K × K) → Counts → Option E → Prop where
  | halt (c) : Trace ops ctx c [] c none
  | error {c : Counts} {g ns entry err}
      (go : history_gc.stop c.1 ctx.budget ctx.auto ns = ok false)
      (can : allowed ctx g = ok true)
      (outcome : Outcome ops entry (.Err err))
      (run : history_gc.unlink ops entry c.1 c.2 = ok (.Err err)) :
      Trace ops ctx c [] c (some err)
  | step {c : Counts} {g ns entry n next tail final err}
      (go : history_gc.stop c.1 ctx.budget ctx.auto ns = ok false)
      (can : allowed ctx g = ok true)
      (outcome : Outcome ops entry (.Ok n))
      (run : history_gc.unlink ops entry c.1 c.2 = ok (.Ok next))
      (rest : Trace ops ctx next tail final err) :
      Trace ops ctx c ((g,n)::tail) final err

theorem refinePrefix {ctx : Context} {c events final err}
    (trace : Trace ops ctx c events final err) : Prefix ctx c events final := by
  induction trace with
  | halt => exact .halt _
  | error => exact .halt _
  | step go can outcome run _ ih =>
    cases outcome with
    | deleted m h =>
      rw [success _ m h] at run
      simp at run
      subst_vars
      exact .unlink _ _ _ _ _ _ go can ih

theorem stopOnError {ctx : Context} (c : Counts) {g ns}
    (go : history_gc.stop c.1 ctx.budget ctx.auto ns = ok false)
    (can : allowed ctx g = ok true) (outcome : Outcome ops entry (.Err e)) :
    Trace ops ctx c [] c (some e) := by
  refine .error go can outcome ?_
  cases outcome with
  | stat h => exact metadataError c h
  | remove m h => exact unlinkError c m h

theorem accounted {ctx : Context} {c events final err}
    (trace : Trace ops ctx c events final err) (initial : c.1.val ≤ ctx.budget.val) :
    final.1.val = c.1.val + events.length ∧ final.1.val ≤ ctx.budget.val ∧
    final.2.val = min limit (c.2.val + (events.map fun e => e.2.val).sum) ∧
    ∀ g, ctx.live g = true → deleted events g = false := by
  have run := refinePrefix trace
  obtain ⟨files,budget,bytes⟩ := totals run initial
  exact ⟨files,budget,bytes,preserved run⟩

-- The budget is computed from the full counts. After eligible deltas,
-- stages are unconditionally eligible, so only their prefix can be used.
theorem stagePrefix {α : Type} (deltas stages : List α) (cap budget : Nat)
    (bound : budget ≤ cap) :
    (deltas ++ stages.take cap).take budget = (deltas ++ stages).take budget := by
  rw [List.take_append, List.take_append, List.take_take]
  have h : budget - deltas.length ≤ cap := by omega
  simp [Nat.min_eq_left h]

end PersistCollectionsProofKernel.HistoryUnlink
