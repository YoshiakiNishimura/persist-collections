import HistoryUnlink

namespace PersistCollectionsProofKernel.HistorySweepLoop
open Aeneas Aeneas.Std Result HistorySweep HistoryUnlink
variable {S C E : Type} (ops : history_gc.Candidate C E)
    (cursor : history_gc.SweepSource S C) (ctx : Context)

-- Only the cursor and individual OS calls are assumed to return.
structure Adapter (remaining : S → Nat) : Prop where
  fetch : ∀ s n, (∃ t, cursor.next s n = ok (none,t)) ∨
    ∃ t g entry ns, cursor.next s n = ok (some (g,entry,ns),t) ∧ remaining t < remaining s
  gate : ∀ t g, cursor.eligible t g = allowed ctx g
  io : ∀ entry, ∃ result, Outcome ops entry result

def answer (c : Counts) (err : Option E) : core.result.Result Counts E :=
  match err with
  | none => .Ok c
  | some e => .Err e

theorem terminates (remaining : S → Nat) (a : Adapter ops cursor ctx remaining)
    (s : S) (c : Counts) :
    ∃ t events final err,
      history_gc.sweep_loop ops cursor s ctx.budget ctx.auto c = ok (answer final err,t) ∧
      Trace ops ctx c events final err := by
  induction h : remaining s using Nat.strong_induction_on generalizing s c with
  | ind n ih =>
    unfold history_gc.sweep_loop
    rw [loop]
    rcases a.fetch s c.1 with ⟨t,empty⟩ | ⟨t,g,entry,ns,read,lt⟩
    · exact ⟨t,[],c,none,by simp only [history_gc.sweep_loop.body,empty,bind_ok,uncurry,answer],.halt _⟩
    have next := ih _ (h ▸ lt) t
    have time := stop_spec c.1 ctx.budget ctx.auto ns
    cases clock : decide (c.1.val ≥ ctx.budget.val ∨
        (ctx.auto ∧ c.1.val > 0 ∧ ns.val ≥ 10000000)) with
    | true =>
      rw [clock] at time
      exact ⟨t,[],c,none,by simp only [history_gc.sweep_loop.body,read,time,bind_ok,uncurry,
        answer,ite_true],.halt _⟩
    | false =>
      rw [clock] at time
      have permit := removable_spec g (g.any fun k => ctx.live k.val) ctx.cut ctx.current ctx.empty
      have gate : ∃ flag, allowed ctx g = ok flag := ⟨_,permit⟩
      obtain ⟨flag,allowedEq⟩ := gate
      have test := (a.gate t g).trans allowedEq
      simp only [history_gc.sweep_loop.body,read,time,bind_ok,uncurry,Bool.false_eq_true,
        ite_false,test]
      cases flag with
      | false =>
        obtain ⟨u,events,final,err,run,trace⟩ := next c rfl
        simp only [Bool.false_eq_true,ite_false,bind_ok]
        exact ⟨u,events,final,err,run,trace⟩
      | true =>
        obtain ⟨result,outcome⟩ := a.io entry
        cases result with
        | Err e =>
          have bad : history_gc.unlink ops entry c.1 c.2 = ok (.Err e) := by
            cases outcome with
            | stat m => exact metadataError c m
            | remove m f => exact unlinkError c m f
          exact ⟨t,[],c,some e,by simp [bad,answer,core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual],
            stopOnError c time allowedEq outcome⟩
        | Ok size =>
          have good : history_gc.unlink ops entry c.1 c.2 = ok (.Ok (add c size)) := by
            cases outcome with
            | deleted m r => exact success c m r
          obtain ⟨u,events,final,err,run,trace⟩ := next (add c size) rfl
          refine ⟨u,(g,size)::events,final,err,?_,.step time allowedEq outcome good trace⟩
          simp only [ite_true,good,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
          exact run

theorem verified (remaining : S → Nat) (a : Adapter ops cursor ctx remaining) (s : S) :
    ∃ t events final err,
      history_gc.sweep ops cursor s ctx.budget ctx.auto = ok (answer final err,t) ∧
      Prefix ctx (0#u64,0#u64) events final ∧
      final.1.val = events.length ∧ final.1.val ≤ ctx.budget.val ∧
      final.2.val = min limit (events.map fun e => e.2.val).sum ∧
      ∀ g, ctx.live g = true → deleted events g = false := by
  obtain ⟨t,events,final,err,run,trace⟩ := terminates ops cursor ctx remaining a s (0#u64,0#u64)
  refine ⟨t,events,final,err,run,refinePrefix trace,?_⟩
  simpa using accounted trace (by simp)

end PersistCollectionsProofKernel.HistorySweepLoop
