import HistoryBarrierFeedback
import HistoryRetention

namespace PersistCollectionsProofKernel.HistoryPlannedSweep
open Aeneas Aeneas.Std Result HistorySweep HistorySweepLoop HistoryFeedback
open Maintenance.Allocator.Mutation.Recursive.HistoryGc
open HistoryRetention HistoryBarrierFeedback

def enabled (x : Sample) :=
  x.eligible > 0#u64 ∨ (x.gaps > 0#u64 ∧ x.pins > 0#u64 ∧ x.files > 0#u64)

theorem policyOf (x : Sample) (a : K) (pending : Option K) (go : enabled x) :
    ∃ i, model x a pending = some (i,code (selected x)) := by
  unfold enabled at go
  unfold model selected
  dsimp only
  split_ifs <;> first | exact ⟨_,rfl⟩ | tauto

def context (s : HistoryDecision.Settings) (live : Nat → Bool) (empty : Bool) : Context :=
  ⟨s.budget,s.auto,s.cut,s.current,live,empty⟩

theorem plannedSweep (old : Runtime) (valid : Valid old.schedule) (o : Observation)
    (go : enabled (planned old o)) (now : K) :
    ∃ s : HistoryDecision.Settings,
      configuredPlan (planned old o) now = ok (s,ordered (selected (planned old o))) ∧
      s.current = now ∧ s.auto = true ∧ s.budget.val = budget (selected (planned old o)) ∧
      ∀ live empty (xs : List (Directory.Entry Unit)) syncErr,
      ∃ events final, ∃ err : Option Unit, ∃ next : Runtime,
        Prefix (context s live empty) (0#u64,0#u64) events final ∧
        Selection (context s live empty) events (Directory.ids xs) ∧
        events.length ≤ budget (selected (planned old o)) ∧
        (∀ g, live g = true → deleted events g = false) ∧
        (∀ g, now.val - keep (selected (planned old o)) ≤ g → g < now.val →
          deleted events g = false) ∧
        tick (context s live empty) xs old o syncErr = ok
          (match err with
           | some _ => (old,0)
           | none => match syncErr with
             | some _ => (old,1)
             | none => (next,1)) ∧
        Valid next.schedule ∧
        next.schedule.1.val = (planned old o).files.val - events.length ∧
        model (planned old o) old.control.1 old.control.2.1 =
          some (next.control.1,code (selected (planned old o))) := by
  obtain ⟨s,call,h,auto,cut,b⟩ := configured (planned old o) now
  refine ⟨s,call,h,auto,b,?_⟩
  intro live empty xs syncErr
  obtain ⟨events,final,err,next,plan,prior,sub,_,safe,run,v,base,choice,ctrl,_,_⟩ :=
    measured (context s live empty) xs old valid o syncErr
  obtain ⟨eq,_,_⟩ := totals prior (Nat.zero_le _)
  change final.1.val = 0 + events.length at eq
  rw [eq,Nat.zero_add] at base
  refine ⟨events,final,err,next,prior,sub,(bounded prior).trans_eq b,safe,?_,run,v,base,?_⟩
  · intro g lo hi
    exact recent prior g (cut.trans_le lo) (by change g < s.current.val; rw [h]; exact hi)
  · obtain ⟨i,yes⟩ := policyOf _ old.control.1 old.control.2.1 go
    rw [yes] at choice
    rw [yes,ctrl]
    unfold decision at choice
    cases p : plan.2 <;> simp [p] at choice
    rw [choice.1]

end PersistCollectionsProofKernel.HistoryPlannedSweep
