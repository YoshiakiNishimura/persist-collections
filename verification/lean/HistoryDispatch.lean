import HistoryBitmap

namespace PersistCollectionsProofKernel.HistoryDispatch
open Aeneas Aeneas.Std Result
open HistorySweep (K Context)
open HistoryOrder (Walk accepts candidatesOf)
open HistoryFront
open HistoryBitmap (span byteAt scan dense_scan)

def reference (xs : List K) := xs.mergeSort (fun a b => decide (a.val ≤ b.val))

theorem perm (xs : List K) : xs.Perm (reference xs) :=
  (List.mergeSort_perm _ _).symm

theorem strict {xs : List K} (nd : xs.Nodup) : (reference xs).Pairwise lt := by
  let : _root_.Std.Total (fun a b : K => a.val ≤ b.val) := ⟨fun a b => Nat.le_total _ _⟩
  let : IsTrans K (fun a b : K => a.val ≤ b.val) := ⟨fun _ _ _ => Nat.le_trans⟩
  have asc : (reference xs).Pairwise le :=
    List.pairwise_mergeSort' (fun a b : K => a.val ≤ b.val) xs
  have ne : (reference xs).Pairwise (· ≠ ·) := (perm xs).nodup_iff.mp nd
  exact (asc.and ne).imp fun {_ _} h =>
    Nat.lt_of_le_of_ne h.1 (fun e => h.2 (UScalar.eq_of_val_eq e))

-- The successful paths after retain. In the pivot case only
-- the prefix is sorted, so the suffix carries no order assumption.
inductive Selection (xs : List K) (limit : Nat) : List K → List K → Prop
  | all {front} (fits : xs.length ≤ limit) (p : front.Perm xs) :
      Selection xs limit front []
  | zero (h : limit = 0) : Selection xs limit [] xs
  | one {b rest} (h : limit = 1) (p : (b::rest).Perm xs)
      (least : ∀ x ∈ rest, lt b x) : Selection xs limit [b] rest
  | split {front pivot rest} (p : (front ++ pivot :: rest).Perm xs)
      (size : front.length = limit)
      (left : ∀ a ∈ front, lt a pivot) (right : ∀ b ∈ rest, lt pivot b) :
      Selection xs limit front (pivot :: rest)

theorem contract {xs front tail : List K} {limit : Nat}
    (sel : Selection xs limit front tail) :
    (front ++ tail).Perm xs ∧ front.length = min limit xs.length ∧
    ∀ a ∈ front, ∀ b ∈ tail, lt a b := by
  cases sel with
  | all fits p => simp [p,p.length_eq,min_eq_right fits]
  | zero h => simp [h]
  | one h p least =>
    have len := p.length_eq
    simp only [List.length_cons] at len
    exact ⟨p,by simp [h,← len],by simpa using least⟩
  | split p size left right =>
    have len := p.length_eq
    simp only [List.length_append,List.length_cons] at len
    exact ⟨p,by omega,pivot_separates left right⟩

-- The accumulator models the generation at the retained index.
def improve (best : Option K) (g : K) : Option K :=
  match best with
  | none => some g
  | some b => if g.val < b.val then some g else some b

def smallest (xs : List K) := xs.foldl improve none

theorem minimum (xs : List K) :
    match smallest xs with
    | none => xs = []
    | some g => g ∈ xs ∧ ∀ x ∈ xs, g.val ≤ x.val := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs g ih =>
    have eq : smallest (xs ++ [g]) = improve (smallest xs) g := by
      simp [smallest]
    rw [eq]
    cases h : smallest xs with
    | none =>
      rw [h] at ih
      change xs = [] at ih
      simp [improve,ih]
    | some b =>
      rw [h] at ih
      obtain ⟨mem,low⟩ := ih
      simp only [improve]
      by_cases better : g.val < b.val
      · rw [ite_eq_left better]
        exact ⟨by simp,fun x hx => by
          rcases List.mem_append.mp hx with old | last
          · exact better.le.trans (low x old)
          · simp at last; subst x; exact Nat.le_refl _⟩
      · rw [ite_eq_right better]
        exact ⟨List.mem_append_left _ mem,fun x hx => by
          rcases List.mem_append.mp hx with old | last
          · exact low x old
          · simp at last; subst x; exact Nat.le_of_not_gt better⟩

theorem singleSlot (xs : List K) (nd : xs.Nodup) :
    ∃ tail, Selection xs 1 (smallest xs).toList tail := by
  have spec := minimum xs
  cases eq : smallest xs with
  | none =>
    rw [eq] at spec
    change xs = [] at spec
    subst xs
    exact ⟨[],.all (by simp) (.refl _)⟩
  | some b =>
    rw [eq] at spec
    obtain ⟨mem,low⟩ := spec
    obtain ⟨l,r,rfl⟩ := List.append_of_mem mem
    have perm : (b::(l ++ r)).Perm (l ++ b::r) := List.perm_middle.symm
    have fresh := (List.nodup_cons.mp (perm.nodup_iff.mpr nd)).1
    refine ⟨l ++ r,.one rfl perm ?_⟩
    intro x hx
    exact Nat.lt_of_le_of_ne (low x (perm.mem_iff.mp (List.mem_cons_of_mem _ hx)))
      (fun e => fresh (UScalar.eq_of_val_eq e ▸ hx))

-- Already ordered, sparse, allocation failure and small inputs share
-- the full path. Only the partial path can discard generations.
inductive Success (ctx : Context) (xs front : List K) : Prop
  | full (p : xs.Perm front) (check : front.IsChain lt)
  | partialSort (s : K × K) (tail : List K)
      (dense : byteAt (xs.foldl span s).1 (xs.foldl span s).2 < xs.length)
      (fresh : scan (xs.foldl span s).1 (fun _ => 0#u8) xs = ok true)
      (sel : Selection (xs.filter (eligible ctx)) ctx.budget.val front tail)
      (check : front.IsChain lt)

def scanOne (ctx : Context) (xs : List K) :=
  xs.foldl (fun best g => if eligible ctx g then improve best g else best) none

theorem denseOne (ctx : Context) (xs : List K) (s : K × K)
    (budget : ctx.budget.val = 1)
    (dense : byteAt (xs.foldl span s).1 (xs.foldl span s).2 < xs.length)
    (fresh : scan (xs.foldl span s).1 (fun _ => 0#u8) xs = ok true) :
    Success ctx xs (scanOne ctx xs).toList := by
  have nd : xs.Nodup := by
    rw [(dense_scan xs s dense).2.2.2] at fresh
    simpa using fresh
  have eq : scanOne ctx xs = smallest (xs.filter (eligible ctx)) := by
    clear nd fresh dense
    unfold scanOne smallest
    induction xs using List.reverseRecOn with
    | nil => rfl
    | append_singleton xs g ih =>
      by_cases h : eligible ctx g = true <;> simp [List.foldl_append,ih,h]
  rw [eq]
  obtain ⟨tail,sel⟩ := singleSlot _ (nd.filter (eligible ctx))
  refine .partialSort s tail dense fresh (budget.symm ▸ sel) ?_
  cases smallest (xs.filter (eligible ctx)) <;> simp

theorem canonical {ctx : Context} {xs front : List K} (n : Nat)
    (success : Success ctx xs front)
    : xs.Nodup ∧ front.IsChain lt ∧
      ((candidatesOf front n).filter (accepts ctx)).take ctx.budget.val =
      ((candidatesOf (reference xs) n).filter (accepts ctx)).take ctx.budget.val := by
  cases success with
  | full p check =>
    let : Trans lt lt lt := ⟨fun a b => Nat.lt_trans a b⟩
    have unique : front.Pairwise (· ≠ ·) := check.pairwise.imp (by
      intro a b h e; subst b; exact Nat.lt_irrefl _ h)
    have nd : xs.Nodup := p.nodup_iff.mpr unique
    have eq : front = reference xs :=
      List.Perm.eq_of_pairwise (fun _ _ _ _ x y =>
        False.elim (Nat.lt_asymm x y)) check.pairwise (strict nd) (p.symm.trans (perm xs))
    exact ⟨nd,check,by rw [eq]⟩
  | partialSort s tail dense fresh sel check =>
    rw [(dense_scan xs s dense).2.2.2] at fresh
    have nd : xs.Nodup := by simpa using fresh
    obtain ⟨p,size,sep⟩ := contract sel
    let : Trans lt lt lt := ⟨fun a b => Nat.lt_trans a b⟩
    have same := (perm xs).filter (eligible ctx)
    rw [same.length_eq] at size
    exact ⟨nd,check,equivalent ctx _ _ _ n (strict nd) (p.trans same) check.pairwise sep size⟩

theorem dispatch {ctx : Context} {xs front : List K} {n : Nat}
    (success : Success ctx xs front)
    {events final} (run : Walk ctx (0#u64,0#u64) (candidatesOf front n) events final) :
    xs.Nodup ∧ events.length ≤ ctx.budget.val ∧
    events.map Prod.fst <+: ((candidatesOf (reference xs) n).filter (accepts ctx)).take ctx.budget.val ∧
    (events.map Prod.fst).Pairwise HistoryOrder.before := by
  obtain ⟨nd,check,eq⟩ := canonical n success
  have res := HistoryOrder.incremental check run
  exact ⟨nd,res.1,by rw [← eq]; exact HistoryOrder.bounded_front run,res.2.2⟩

open HistoryOrder (Event Candidate)
open HistorySweep (Counts allowed remaining)

-- A clean exit excludes early timeout, metadata failure and failed unlink.
inductive Clean (ctx : Context) :
    Counts → List Candidate → List Event → Counts → Prop where
  | exhausted (c) : Clean ctx c [] [] c
  | capped (c : Counts) (rest) (hit : c.1.val = ctx.budget.val) : Clean ctx c rest [] c
  | skip {c rest events final} (g ns)
      (go : history_gc.stop c.1 ctx.budget ctx.auto ns = ok false)
      (reject : allowed ctx g = ok false)
      (tail : Clean ctx c rest events final) : Clean ctx c (g::rest) events final
  | unlink {c next rest events final} (g size ns)
      (go : history_gc.stop c.1 ctx.budget ctx.auto ns = ok false)
      (can : allowed ctx g = ok true)
      (done : history_gc.account c.1 c.2 size true = ok next)
      (tail : Clean ctx next rest events final) :
      Clean ctx c (g::rest) ((g,size)::events) final

theorem exit_cases {ctx : Context} {c cs events final} (run : Clean ctx c cs events final) :
    Walk ctx c cs events final ∧
    (events.map Prod.fst = cs.filter (accepts ctx) ∨ final.1.val = ctx.budget.val) := by
  induction run with
  | exhausted => exact ⟨.halt _ _,.inl rfl⟩
  | capped _ _ hit => exact ⟨.halt _ _,.inr hit⟩
  | skip g ns go reject _ ih =>
    refine ⟨.skip g ns go reject ih.1,?_⟩
    rw [HistoryOrder.check] at reject
    simp at reject
    simpa [reject] using ih.2
  | unlink g size ns go can done _ ih =>
    refine ⟨.unlink g size ns go can done ih.1,?_⟩
    rw [HistoryOrder.check] at can
    simp at can
    simpa [can] using ih.2

theorem complete {ctx : Context} {xs front : List K} {n : Nat}
    (success : Success ctx xs front)
    {events final} (clean : Clean ctx (0#u64,0#u64) (candidatesOf front n) events final) :
    events.map Prod.fst =
      ((candidatesOf (reference xs) n).filter (accepts ctx)).take ctx.budget.val := by
  obtain ⟨run,exit⟩ := exit_cases clean
  obtain ⟨_,bound,pre,_⟩ := dispatch success run
  rcases exit with exhausted | hit
  · rw [← (canonical n success).2.2,← exhausted,List.take_of_length_le (by simpa using bound)]
  · have total := (HistorySweep.totals (HistoryOrder.sweep run) (by simp)).1
    simp at total
    apply pre.eq_of_length_le
    simp only [List.length_take,List.length_map]
    omega

open HistoryDecision (Settings context)
open HistoryCounts (roots)
open PersistCollections.BPlusTree.Cow.Sessions (Values)
open PersistCollections.BPlusTree.Cow.Sessions.MVCC

theorem conflict {p : Slice K} {s : Settings} {samples pins o}
    (pinScan : HistoryPins.Scan samples pins o) {b : K} (busy : (b,false) ∈ samples)
    (len : Std.Usize) (size : len.val = pins.length)
    (sortRun : HistoryLazy.order pins len = ok (roots p))
    (room : pins.length + 1 < 2 ^ UScalarTy.Usize.numBits)
    {xs front : List K} {n : Nat} (success : Success (context p s) xs front)
    {events final} (run : Walk (context p s) (0#u64,0#u64) (candidatesOf front n) events final)
    (log : List Segment) (state : Values) (t : Trace) (q : Query t) :
    final.1.val = events.length ∧ final.1.val ≤ s.budget.val ∧
    final.2.val = min HistorySweep.limit (events.map fun e => e.2.val).sum ∧
    events.map Prod.fst <+: ((candidatesOf (reference xs) n).filter
      (accepts (context p s))).take s.budget.val ∧
    (HistoryValid state (((needed b.val (remaining events log)).filter
      (intersects q)).map Segment.rows) t ↔
      Valid state (current state ((needed b.val log).map Segment.rows)) t) := by
  have checked := (canonical n success).2.1
  have valid := (HistoryOrder.conflict pinScan busy len size sortRun room checked run
    log state t q).2.2.2
  obtain ⟨count,bound,bytes⟩ := HistorySweep.totals (HistoryOrder.sweep run) (by simp)
  exact ⟨by simpa using count,bound,by simpa using bytes,
    (dispatch success run).2.2.1,valid⟩

end PersistCollectionsProofKernel.HistoryDispatch
