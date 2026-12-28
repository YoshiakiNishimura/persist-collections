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

-- The three successful paths after retain. In the pivot case only
-- the prefix is sorted, so the suffix carries no order assumption.
inductive Selection (xs : List K) (limit : Nat) : List K → List K → Prop
  | all {front} (fits : xs.length ≤ limit) (p : front.Perm xs) :
      Selection xs limit front []
  | zero (h : limit = 0) : Selection xs limit [] xs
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
  | split p size left right =>
    have len := p.length_eq
    simp only [List.length_append,List.length_cons] at len
    exact ⟨p,by omega,pivot_separates left right⟩

-- Already ordered, sparse, allocation failure and small inputs share
-- the full path. Only the partial path can discard generations.
inductive Success (ctx : Context) (xs front : List K) : Prop
  | full (p : xs.Perm front) (check : front.IsChain lt)
  | partialSort (s : K × K) (tail : List K)
      (dense : byteAt (xs.foldl span s).1 (xs.foldl span s).2 < xs.length)
      (fresh : scan (xs.foldl span s).1 (fun _ => 0#u8) xs = ok true)
      (sel : Selection (xs.filter (eligible ctx)) ctx.budget.val front tail)
      (check : front.IsChain lt)

theorem dispatch {ctx : Context} {xs front : List K} {n : Nat}
    (success : Success ctx xs front)
    {events final} (run : Walk ctx (0#u64,0#u64) (candidatesOf front n) events final) :
    xs.Nodup ∧ events.length ≤ ctx.budget.val ∧
    events.map Prod.fst <+: ((candidatesOf (reference xs) n).filter (accepts ctx)).take ctx.budget.val ∧
    (events.map Prod.fst).Pairwise HistoryOrder.before := by
  cases success with
  | full p check =>
    let : Trans lt lt lt := ⟨fun a b => Nat.lt_trans a b⟩
    have unique : front.Pairwise (· ≠ ·) := check.pairwise.imp (by
      intro a b h e; subst b; exact Nat.lt_irrefl _ h)
    have nd : xs.Nodup := p.nodup_iff.mpr unique
    have eq : front = reference xs :=
      List.Perm.eq_of_pairwise (fun _ _ _ _ x y =>
        False.elim (Nat.lt_asymm x y)) check.pairwise (strict nd) (p.symm.trans (perm xs))
    have res := HistoryOrder.incremental check run
    exact ⟨nd,res.1,by rw [← eq]; exact HistoryOrder.bounded_front run,res.2.2⟩
  | partialSort s tail dense fresh sel check =>
    rw [(dense_scan xs s dense).2.2.2] at fresh
    have nd : xs.Nodup := by simpa using fresh
    obtain ⟨p,size,sep⟩ := contract sel
    exact ⟨nd,matches_full (strict nd) (perm xs) p check sep size run⟩

end PersistCollectionsProofKernel.HistoryDispatch
