import HistoryUnlink

namespace PersistCollectionsProofKernel.HistorySweepLoop
open Aeneas Aeneas.Std Result HistorySweep HistoryUnlink
variable {S C E : Type} (ops : history_gc.Candidate C E)
    (cursor : history_gc.SweepSource S C) (ctx : Context)

-- Only the cursor and individual OS calls are assumed to return.
structure Adapter (remaining : S → List (Option K)) : Prop where
  fetch : ∀ s n, (∃ t, cursor.next s n = ok (none,t)) ∨
    ∃ t g entry ns, cursor.next s n = ok (some (g,entry,ns),t) ∧ remaining s = g :: remaining t
  gate : ∀ t g, cursor.eligible t g = allowed ctx g
  io : ∀ entry, ∃ result, Outcome ops entry result

def answer (c : Counts) (err : Option E) : core.result.Result Counts E :=
  match err with
  | none => .Ok c
  | some e => .Err e

-- A stop or failed unlink produces no more successes. In particular
-- an eligible entry can never be skipped on the way to another success.
inductive Selection (cfg : Context) :
    List (Option K × K) → List (Option K) → Prop where
  | halt (ids) : Selection cfg [] ids
  | skip {events ids g} (gate : allowed cfg g = ok false)
      (tail : Selection cfg events ids) : Selection cfg events (g::ids)
  | take {events ids g size} (gate : allowed cfg g = ok true)
      (tail : Selection cfg events ids) : Selection cfg ((g,size)::events) (g::ids)

theorem Selection.sublist {cfg events ids} (sel : Selection cfg events ids) :
    (events.map Prod.fst).Sublist ids := by
  induction sel with
  | halt => simp
  | skip _ _ ih => exact ih.cons _
  | take _ _ ih => exact ih.cons_cons _

theorem terminates (remaining : S → List (Option K)) (a : Adapter ops cursor ctx remaining)
    (s : S) (c : Counts) :
    ∃ t events final err,
      history_gc.sweep_loop ops cursor s ctx.budget ctx.auto c = ok (answer final err,t) ∧
      Trace ops ctx c events final err ∧ Selection ctx events (remaining s) := by
  induction h : (remaining s).length using Nat.strong_induction_on generalizing s c with
  | ind n ih =>
    unfold history_gc.sweep_loop
    rw [loop]
    rcases a.fetch s c.1 with ⟨t,empty⟩ | ⟨t,g,entry,ns,read,head⟩
    · exact ⟨t,[],c,none,by simp only [history_gc.sweep_loop.body,empty,bind_ok,uncurry,answer],.halt _,.halt _⟩
    have lt : (remaining t).length < n := by rw [head,List.length_cons] at h; omega
    have next := ih _ lt t
    have time := stop_spec c.1 ctx.budget ctx.auto ns
    cases clock : decide (c.1.val ≥ ctx.budget.val ∨
        (ctx.auto ∧ c.1.val > 0 ∧ ns.val ≥ 10000000)) with
    | true =>
      rw [clock] at time
      exact ⟨t,[],c,none,by simp only [history_gc.sweep_loop.body,read,time,bind_ok,uncurry,
        answer,ite_true],.halt _,.halt _⟩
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
        obtain ⟨u,events,final,err,run,trace,sub⟩ := next c rfl
        simp only [Bool.false_eq_true,ite_false,bind_ok]
        exact ⟨u,events,final,err,run,trace,by rw [head]; exact .skip allowedEq sub⟩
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
            stopOnError c time allowedEq outcome,.halt _⟩
        | Ok size =>
          have good : history_gc.unlink ops entry c.1 c.2 = ok (.Ok (add c size)) := by
            cases outcome with
            | deleted m r => exact success c m r
          obtain ⟨u,events,final,err,run,trace,sub⟩ := next (add c size) rfl
          refine ⟨u,(g,size)::events,final,err,?_,.step time allowedEq outcome good trace,by rw [head]; exact .take allowedEq sub⟩
          simp only [ite_true,good,bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
          exact run

theorem verified (remaining : S → List (Option K)) (a : Adapter ops cursor ctx remaining) (s : S) :
    ∃ t events final err,
      history_gc.sweep ops cursor s ctx.budget ctx.auto = ok (answer final err,t) ∧
      Selection ctx events (remaining s) ∧
      Prefix ctx (0#u64,0#u64) events final ∧
      final.1.val = events.length ∧ final.1.val ≤ ctx.budget.val ∧
      final.2.val = min limit (events.map fun e => e.2.val).sum ∧
      ∀ g, ctx.live g = true → deleted events g = false := by
  obtain ⟨t,events,final,err,run,trace,sub⟩ := terminates ops cursor ctx remaining a s (0#u64,0#u64)
  refine ⟨t,events,final,err,run,sub,refinePrefix trace,?_⟩
  simpa using accounted trace (by simp)

namespace Directory

structure Entry (ε : Type) where
  generation : Option K
  elapsed : Std.U128
  size : core.result.Result K ε
  remove : core.result.Result Unit ε

def files : history_gc.Candidate (Entry E) E where
  size x := ok x.size
  remove x := ok x.remove

def source (cfg : Context) : history_gc.SweepSource (List (Entry E)) (Entry E) where
  next xs removed := match xs with
    | [] => ok (none,[])
    | x::rest =>
      let ns := if cfg.auto && removed.val > 0 then x.elapsed else 0#u128
      ok (some (x.generation,x,ns),rest)
  eligible _ g := allowed cfg g

def ids (xs : List (Entry E)) := xs.map Entry.generation

theorem adapter (cfg : Context) :
    Adapter (files (E := E)) (source cfg) cfg ids := by
  constructor
  · intro xs n
    cases xs with
    | nil => exact Or.inl ⟨[],rfl⟩
    | cons x xs => exact Or.inr ⟨xs,x.generation,x,_,rfl,rfl⟩
  · intros; rfl
  · rintro ⟨g,ns,size,remove⟩
    cases size with
    | Err e => exact ⟨.Err e,.stat rfl⟩
    | Ok n =>
      cases remove with
      | Err e => exact ⟨.Err e,.remove (n := n) rfl rfl⟩
      | Ok u => exact ⟨.Ok n,.deleted rfl rfl⟩

open PersistCollections.BPlusTree.Cow.Sessions (Values)
open PersistCollections.BPlusTree.Cow.Sessions.MVCC
open PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection

theorem conflicts (cfg : Context) (xs : List (Entry E))
    (mode : Strategy) (pins chain : List Nat)
    (bound : cfg.live = protect mode cfg.current.val pins chain)
    (b : Nat) (live : b ∈ pins) (sorted : chain.Pairwise (· > ·))
    (log : List Segment) (complete : ∀ z ∈ log, b ≤ z.base → z.base ∈ chain)
    (state : Values) (t : Trace) (q : Query t) :
    ∃ rest events final err,
      history_gc.sweep files (source cfg) xs cfg.budget cfg.auto = ok (answer final err,rest) ∧
      (events.map Prod.fst).Sublist (ids xs) ∧
      final.1.val = events.length ∧ final.1.val ≤ cfg.budget.val ∧
      (HistoryValid state (((needed b (remaining events log)).filter
        (intersects q)).map Segment.rows) t ↔
        Valid state (current state ((needed b log).map Segment.rows)) t) := by
  obtain ⟨rest,events,final,err,run,sub,prior,n,limit,_,_⟩ :=
    verified files (source cfg) cfg ids (adapter cfg) xs
  exact ⟨rest,events,final,err,run,sub.sublist,n,limit,
    prefix_equivalent prior mode pins chain bound b live sorted log complete state t q⟩

end Directory
end PersistCollectionsProofKernel.HistorySweepLoop
