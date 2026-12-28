import HistoryRetention

namespace PersistCollectionsProofKernel.HistoryOrder
open Aeneas Aeneas.Std Result
open HistorySweep (Context Counts K Prefix allowed add deleted remaining)
abbrev Candidate := Option K
abbrev Event := Candidate × K

def accepts (ctx : Context) (g : Candidate) : Bool :=
  match g with
  | none => true
  | some k => decide (ctx.live k.val = false ∧ (k < ctx.cut ∨ (ctx.empty ∧ k ≥ ctx.current)))

theorem check (ctx : Context) (g : Candidate) :
    allowed ctx g = ok (accepts ctx g) := by
  rw [allowed,HistorySweep.removable_spec]
  cases g <;> simp [accepts]

-- Successful unlinks record the generation and length. A halt at any
-- remaining suffix covers budget, timeout, interruption and metadata error.
inductive Walk (ctx : Context) :
    Counts → List Candidate → List Event → Counts → Prop where
  | halt (c rest) : Walk ctx c rest [] c
  | skip {c rest events final} (g ns)
      (go : history_gc.stop c.1 ctx.budget ctx.auto ns = ok false)
      (reject : allowed ctx g = ok false)
      (tail : Walk ctx c rest events final) : Walk ctx c (g::rest) events final
  | failed {c final} (g rest size ns)
      (go : history_gc.stop c.1 ctx.budget ctx.auto ns = ok false)
      (can : allowed ctx g = ok true)
      (err : history_gc.account c.1 c.2 size false = ok final) :
      Walk ctx c (g::rest) [] final
  | unlink {c next rest events final} (g size ns)
      (go : history_gc.stop c.1 ctx.budget ctx.auto ns = ok false)
      (can : allowed ctx g = ok true)
      (done : history_gc.account c.1 c.2 size true = ok next)
      (tail : Walk ctx next rest events final) :
      Walk ctx c (g::rest) ((g,size)::events) final

variable {ctx : Context} {c final : Counts} {candidates : List Candidate} {events : List Event}

theorem sweep (run : Walk ctx c candidates events final) :
    Prefix ctx c events final := by
  induction run with
  | halt => exact .halt _
  | skip _ _ _ _ _ ih => exact ih
  | failed _ _ _ _ _ _ err =>
    rw [HistorySweep.failed] at err
    simp at err
    subst_vars
    exact .halt _
  | unlink g size ns go can done _ ih =>
    rw [HistorySweep.account_spec] at done
    simp at done
    subst_vars
    exact .unlink _ _ _ ns _ _ go can ih

theorem accepted_prefix (run : Walk ctx c candidates events final) :
    events.map Prod.fst <+: candidates.filter (accepts ctx) := by
  induction run with
  | halt => exact List.nil_prefix
  | failed => exact List.nil_prefix
  | skip g ns go reject tail ih =>
    rw [check] at reject
    simp at reject
    simpa [reject] using ih
  | unlink g size ns go can done tail ih =>
    rw [check] at can
    simp at can
    obtain ⟨suffix,eq⟩ := ih
    exact ⟨suffix,by simp [can,eq]⟩

def candidatesOf (deltas : List K) (stages : Nat) : List Candidate :=
  deltas.map some ++ List.replicate stages none

def before : Candidate → Candidate → Prop
  | some a, some b => a.val < b.val
  | _, none => True
  | none, some _ => False

theorem ordered (ds : List K) (n : Nat)
    (checked : ds.IsChain (fun a b => a.val < b.val)) :
    (candidatesOf ds n).Pairwise before := by
  have trans : Trans (fun a b : K => a.val < b.val) (fun a b : K => a.val < b.val)
      (fun a b : K => a.val < b.val) := ⟨fun h k => Nat.lt_trans h k⟩
  unfold candidatesOf
  rw [List.pairwise_append,List.pairwise_map,List.pairwise_replicate]
  refine ⟨checked.pairwise,Or.inr trivial,?_⟩
  intro a _ b hb
  have eq := (List.mem_replicate.mp hb).2
  subst b
  cases a <;> trivial

theorem oldest_first {ds : List K} {n : Nat}
    (checked : ds.IsChain (fun a b => a.val < b.val))
    (run : Walk ctx c (candidatesOf ds n) events final) :
    (events.map Prod.fst).Pairwise before :=
  (ordered ds n checked).sublist ((accepted_prefix run).sublist.trans List.filter_sublist)

theorem incremental {ds : List K} {n : Nat}
    (checked : ds.IsChain (fun a b => a.val < b.val))
    (run : Walk ctx (0#u64,0#u64) (candidatesOf ds n) events final) :
    events.length ≤ ctx.budget.val ∧
    events.map Prod.fst <+: (candidatesOf ds n).filter (accepts ctx) ∧
    (events.map Prod.fst).Pairwise before :=
  ⟨HistoryRetention.bounded (sweep run),accepted_prefix run,oldest_first checked run⟩

theorem zero_budget (run : Walk ctx (0#u64,0#u64) candidates events final)
    (zero : ctx.budget.val = 0) : events = [] := by
  have bound := HistoryRetention.bounded (sweep run)
  exact List.length_eq_zero_iff.mp (by omega)

-- The same candidate trace refines the concrete reference-counted sweep.
open HistoryDecision (Settings context Run)
open HistoryCounts (roots)
variable {p : Slice K} {s : Settings}

theorem reference_run (sorted : (roots p).Pairwise (· ≤ ·))
    (room : p.val.length + 1 < 2 ^ UScalarTy.Usize.numBits)
    (run : Walk (context p s) c candidates events final) :
    Run p s c events final := by
  induction run with
  | halt => exact .halt _
  | skip g ns go reject tail ih =>
    exact .skip g ns go (by rw [HistoryDecision.decision sorted room]; exact reject) ih
  | failed g rest size ns go can err =>
    exact .failed g size ns go (by rw [HistoryDecision.decision sorted room]; exact can) err
  | unlink g size ns go can done tail ih =>
    exact .unlink g size ns go (by rw [HistoryDecision.decision sorted room]; exact can) done ih

open PersistCollections.BPlusTree.Cow.Sessions (Values)
open PersistCollections.BPlusTree.Cow.Sessions.MVCC

theorem conflict {xs pins o} (scan : HistoryPins.Scan xs pins o)
    {b : K} (busy : (b,false) ∈ xs)
    (len : Std.Usize) (size : len.val = pins.length)
    (sortRun : HistoryLazy.order pins len = ok (roots p))
    (room : pins.length + 1 < 2 ^ UScalarTy.Usize.numBits)
    {ds : List K} {n : Nat} (checked : ds.IsChain (fun a b => a.val < b.val))
    (run : Walk (context p s) (0#u64,0#u64) (candidatesOf ds n) events final)
    (log : List Segment) (state : Values) (t : Trace) (q : Query t) :
    events.length ≤ s.budget.val ∧
    events.map Prod.fst <+: (candidatesOf ds n).filter (accepts (context p s)) ∧
    (events.map Prod.fst).Pairwise before ∧
    (HistoryValid state (((needed b.val (remaining events log)).filter
      (intersects q)).map Segment.rows) t ↔
      Valid state (current state ((needed b.val log).map Segment.rows)) t) := by
  obtain ⟨bound,order,asc⟩ := incremental checked run
  obtain ⟨ys,call,perm,sorted⟩ := HistoryLazy.prepared pins len size
  rw [sortRun] at call
  have eq : roots p = ys := by simpa using call
  subst ys
  have capacity := room
  rw [← perm.length_eq] at capacity
  simp only [roots,List.length_map] at capacity
  exact ⟨bound,order,asc,(HistoryDecision.endToEnd scan busy len size sortRun room
    (reference_run sorted capacity run) (Nat.zero_le _) log state t q).2.2.2⟩

-- A bounded selector need only preserve the first budget eligible entries.
-- The remaining suffix cannot be reached by a successful unlink.
theorem bounded_front (run : Walk ctx (0#u64,0#u64) candidates events final) :
    events.map Prod.fst <+: (candidates.filter (accepts ctx)).take ctx.budget.val := by
  have size : (events.map Prod.fst).length ≤ ctx.budget.val := by
    simpa using HistoryRetention.bounded (sweep run)
  obtain ⟨suffix,eq⟩ := accepted_prefix run
  rw [← eq,List.take_append,List.take_of_length_le size]
  exact ⟨_,rfl⟩

end PersistCollectionsProofKernel.HistoryOrder
