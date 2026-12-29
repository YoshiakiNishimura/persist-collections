import HistorySweepLoop

namespace PersistCollectionsProofKernel.HistoryBarrier
open Aeneas Aeneas.Std Result HistorySweep HistorySweepLoop
variable {B E T : Type} {barrier : history_gc.SweepBarrier B E} {b next : B}

theorem bypass (barrier : history_gc.SweepBarrier B E) (b : B) (e : E) :
    history_gc.finish_sweep barrier (.Err e) b = ok (.Err e,b) := by
  simp [history_gc.finish_sweep,core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem synced (c : Counts) (h : barrier.sync b = ok (.Ok (),next)) :
    history_gc.finish_sweep barrier (.Ok c) b = ok (.Ok c,next) := by
  simp [history_gc.finish_sweep,core.result.Result.Insts.CoreOpsTry.branch,h]

theorem failedSync (c : Counts) (e : E) (h : barrier.sync b = ok (.Err e,next)) :
    history_gc.finish_sweep barrier (.Ok c) b = ok (.Err e,next) := by
  simp [history_gc.finish_sweep,core.result.Result.Insts.CoreOpsTry.branch,h,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

-- An instrumented sync callback distinguishes no call from one failed call.
def countedSync (err : Option E) : history_gc.SweepBarrier Nat E where
  sync n := ok ((match err with | none => .Ok () | some e => .Err e),n+1)

def finish (old : T) (feedback : Counts → T) (counts : Counts)
    (err syncErr : Option E) (n : Nat) := do
  let (r,calls) ← history_gc.finish_sweep (countedSync syncErr) (answer counts err) n
  let candidate : core.result.Result T E := match r with
    | .Err e => .Err e
    | .Ok stats => .Ok (feedback stats)
  let (result,state) ← history_gc.publish old candidate
  ok (result,state,calls)

theorem publication (old : T) (feedback : Counts → T) (counts : Counts)
    (err syncErr : Option E) (n : Nat) :
    finish old feedback counts err syncErr n = ok
      (match err with
       | some e => (.Err e,old,n)
       | none => match syncErr with
         | some e => (.Err e,old,n+1)
         | none => (.Ok (),feedback counts,n+1)) := by
  cases err <;> cases syncErr <;>
    simp [finish,answer,history_gc.finish_sweep,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      countedSync,history_gc.publish]

-- This composition models the active sweep branch of an adaptive tick.
-- The error result carries no counts even when a prefix was removed.
def active (cfg : Context) (xs : List (Directory.Entry E))
    (old : T) (feedback : Counts → T) (syncErr : Option E) := do
  let (r,_) ← history_gc.sweep Directory.files (Directory.source cfg) xs cfg.budget cfg.auto
  let (out,calls) ← history_gc.finish_sweep (countedSync syncErr) r 0
  let candidate : core.result.Result T E := match out with
    | .Err e => .Err e
    | .Ok stats => .Ok (feedback stats)
  let (result,state) ← history_gc.publish old candidate
  ok (result,state,calls)

theorem activeSpec (cfg : Context) (xs : List (Directory.Entry E))
    (old : T) (feedback : Counts → T) (syncErr : Option E) :
    ∃ events final, ∃ err : Option E,
      Prefix cfg (0#u64,0#u64) events final ∧
      (events.map Prod.fst).Sublist (Directory.ids xs) ∧
      final.1.val ≤ cfg.budget.val ∧
      (∀ g, cfg.live g = true → deleted events g = false) ∧
      active cfg xs old feedback syncErr = ok
        (match err with
         | some e => (.Err e,old,0)
         | none => match syncErr with
           | some e => (.Err e,old,1)
           | none => (.Ok (),feedback final,1)) := by
  obtain ⟨rest,events,final,err,run,sub,prior,_,bound,_,safe⟩ :=
    verified Directory.files (Directory.source cfg) cfg Directory.ids (Directory.adapter cfg) xs
  refine ⟨events,final,err,prior,sub.sublist,bound,safe,?_⟩
  unfold active
  simpa [run,finish] using publication old feedback final err syncErr 0

end PersistCollectionsProofKernel.HistoryBarrier
