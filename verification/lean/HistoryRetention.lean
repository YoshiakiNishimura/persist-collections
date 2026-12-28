import HistoryScores
namespace PersistCollectionsProofKernel.HistoryRetention
open Aeneas Aeneas.Std Result
open HistorySweep (K Context Counts Prefix allowed deleted remaining)
open HistoryDecision (Settings)
open history_gc (Retention)

-- Staging entries and abandoned generations at or above current are
-- outside the published retention interval.
theorem recent {ctx : Context} {c final : Counts} {events}
    (run : Prefix ctx c events final) (g : Nat)
    (lo : ctx.cut.val ≤ g) (hi : g < ctx.current.val) :
    deleted events g = false := by
  induction run with
  | halt => rfl
  | unlink c gen size ns rest final go can tail ih =>
    cases gen with
    | none => simpa [deleted] using ih
    | some k =>
      have ne : g ≠ k.val := by
        intro eq
        subst g
        unfold allowed at can
        rw [HistorySweep.removable_spec] at can
        simp at can
        omega
      simpa [deleted,ne] using ih

theorem bounded {ctx : Context} {final : Counts} {events}
    (run : Prefix ctx (0#u64,0#u64) events final) :
    events.length ≤ ctx.budget.val := by
  obtain ⟨eq,le,_⟩ := HistorySweep.totals run (Nat.zero_le _)
  change final.1.val = 0 + events.length at eq
  omega

def keep : Retention → Nat
  | .KeepRecent n => n.val
  | _ => 0

def budget : Retention → Nat
  | .Incremental n => n.val
  | _ => 18446744073709551615

def ordered : Retention → Bool
  | .Incremental _ => true
  | _ => false

open Maintenance.Allocator.Mutation.Recursive.HistoryGc
open Maintenance.Allocator.Mutation.Recursive.Planner (bound)
open Maintenance.Allocator.Mutation.Recursive.ReplicaCost (cap)
open HistoryScores (scored priced)
open HistoryMode (index Mode)

def configure (r : Retention) (now : K) (auto : Bool) : Result (Settings × Bool) := do
  let limits ← history_gc.limits r now
  ok (⟨limits.2.1,auto,limits.1,now⟩,limits.2.2)

theorem limits (r : Retention) (now : K) :
    ∃ cut n, history_gc.limits r now = ok (cut,n,ordered r) ∧
      cut.val = now.val - keep r ∧ n.val = budget r := by
  cases r with
  | Eager => exact ⟨_,_,rfl,rfl,rfl⟩
  | Incremental n => exact ⟨_,_,rfl,rfl,rfl⟩
  | KeepRecent n =>
    have l := bound now
    rw [history_gc.limits,difference_spec,bind_ok]
    refine ⟨_,_,rfl,?_,rfl⟩
    simp only [keep,cap,UScalar.ofNatCore_val_eq]
    omega

def selected (x : Sample) : Retention :=
  if x.files > x.budget ∨ x.bytes ≥ 67108864#u64 then .Incremental x.budget else
  if x.growth ≥ 4#u64 ∧ x.eligible > 2#u64 then .KeepRecent 2#u64 else .Eager

def code : Retention → K
  | .Eager => 0#u64
  | .KeepRecent _ => 1#u64
  | .Incremental _ => 2#u64

def choose (x : Sample) :=
  history_gc.retention x.files x.bytes x.budget x.growth x.eligible

theorem chooses (x : Sample) : choose x = ok (selected x) := by
  simp only [choose,history_gc.retention,policy_spec,bind_ok,selected]
  split_ifs <;> rfl

theorem plan_code (old : Mode) (pending : Option K) (changes : K)
    (a : HistoryArray.Costs) (x : Sample) :
    ∃ out, scored old pending changes a x true = ok out ∧
      ∀ i p, decision out = some (i,p) → p = code (selected x) := by
  obtain ⟨out,call,eq⟩ := HistoryScores.chosen old pending changes a x
  refine ⟨out,call,?_⟩
  intro i p yes
  rw [eq] at yes
  unfold model at yes
  dsimp only at yes
  have tag : (if x.files > x.budget ∨ x.bytes ≥ 67108864#u64 then 2#u64 else
      if x.growth ≥ 4#u64 ∧ x.eligible > 2#u64 then 1#u64 else 0#u64) =
      code (selected x) := by unfold selected; split_ifs <;> rfl
  split at yes
  · exact (Prod.mk.inj (Option.some.inj yes)).2.symm.trans tag
  · split at yes
    · exact (Prod.mk.inj (Option.some.inj yes)).2.symm.trans tag
    · contradiction

def configuredPlan (x : Sample) (now : K) : Result (Settings × Bool) := do
  let r ← choose x
  configure r now true

theorem configured (x : Sample) (now : K) :
    ∃ s : Settings, configuredPlan x now = ok (s,ordered (selected x)) ∧
      s.current = now ∧ s.auto = true ∧ s.cut.val = now.val - keep (selected x) ∧
      s.budget.val = budget (selected x) := by
  obtain ⟨cut,n,run,c,b⟩ := limits (selected x) now
  exact ⟨⟨n,true,cut,now⟩,by rw [configuredPlan,chooses,bind_ok,configure,run,bind_ok],rfl,rfl,c,b⟩

-- No assumption on protection or candidate order is needed to establish
-- the budget and retention interval for any successful unlink prefix.
theorem enforced (x : Sample) (now : K) :
    ∃ s : Settings, configuredPlan x now = ok (s,ordered (selected x)) ∧
      ∀ (live : Nat → Bool) (empty : Bool) events final,
        Prefix ⟨s.budget,s.auto,s.cut,s.current,live,empty⟩ (0#u64,0#u64) events final →
        events.length ≤ budget (selected x) ∧
        ∀ g, now.val - keep (selected x) ≤ g → g < now.val → deleted events g = false := by
  obtain ⟨s,call,h,_,cut,b⟩ := configured x now
  refine ⟨s,call,?_⟩
  intro live empty events final run
  refine ⟨(bounded run).trans_eq b,?_⟩
  intro g lo hi
  exact recent run g (cut.trans_le lo) (by change g < s.current.val; rw [h]; exact hi)

open PersistCollections.BPlusTree.Cow.Sessions (Values)
open PersistCollections.BPlusTree.Cow.Sessions.MVCC

theorem references {xs pins o} (scan : HistoryPins.Scan xs pins o)
    {p : Slice K} {b : K} (busy : (b,false) ∈ xs)
    (len : Std.Usize) (size : len.val = pins.length)
    (sortRun : HistoryLazy.order pins len = ok (HistoryCounts.roots p))
    (room : pins.length + 1 < 2 ^ UScalarTy.Usize.numBits)
    (x : Sample) (now : K) :
    ∃ s : Settings, configuredPlan x now = ok (s,ordered (selected x)) ∧
      ∀ events final, HistoryDecision.Run p s (0#u64,0#u64) events final →
        events.length ≤ budget (selected x) ∧
        ∀ (log : List Segment) (state : Values) (t : Trace) (q : Query t),
          HistoryValid state (((needed b.val (remaining events log)).filter
            (intersects q)).map Segment.rows) t ↔
            Valid state (current state ((needed b.val log).map Segment.rows)) t := by
  obtain ⟨s,call,_,_,_,bound⟩ := configured x now
  refine ⟨s,call,?_⟩
  intro events final run
  have total := HistoryDecision.endToEnd scan busy len size sortRun room run (Nat.zero_le _)
  refine ⟨?_,fun log state t q => (total log state t q).2.2.2⟩
  obtain ⟨ys,sorted,perm,asc⟩ := HistoryLazy.prepared pins len size
  rw [sortRun] at sorted
  have eq : HistoryCounts.roots p = ys := by simpa using sorted
  subst ys
  rw [← perm.length_eq] at room
  simp only [HistoryCounts.roots,List.length_map] at room
  exact (bounded (HistoryDecision.refineRun asc room run)).trans_eq bound

end PersistCollectionsProofKernel.HistoryRetention
