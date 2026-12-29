import HistoryDispatch

namespace PersistCollectionsProofKernel.HistoryWinner
open Aeneas Aeneas.Std Result
open HistorySweep (K Context)
open HistoryDispatch HistoryFront
open HistoryBitmap (span byteAt scan)

variable {H : Type}
abbrev State := Nat × Option (K × Nat)

def step (ctx : Context) (s : State) (row : K × H) : State :=
  (s.1 + 1, if eligible ctx row.1 && s.2.all (fun p => decide (row.1.val < p.1.val))
    then some (row.1,s.1) else s.2)

def winner (ctx : Context) (xs : List (K × H)) := xs.foldl (step ctx) (0,none)

theorem invariant (ctx : Context) (xs : List (K × H)) :
    (winner ctx xs).1 = xs.length ∧
    (winner ctx xs).2.map Prod.fst = scanOne ctx (xs.map Prod.fst) ∧
    ∀ g i, (winner ctx xs).2 = some (g,i) → ∃ h, xs[i]? = some (g,h) := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨rfl,rfl,by simp [winner]⟩
  | append_singleton xs x ih =>
    obtain ⟨len,model,valid⟩ := ih
    have next : winner ctx (xs ++ [x]) = step ctx (winner ctx xs) x := by
      simp [winner]
    rw [next,step,len]
    refine ⟨by simp,?_,?_⟩
    · simp only [List.map_append,List.map_singleton,scanOne,List.foldl_append,
        List.foldl_cons,List.foldl_nil]
      unfold scanOne at model
      rw [← model]
      cases p : (winner ctx xs).2 with
      | none => cases e : eligible ctx x.1 <;> simp [improve]
      | some b => cases e : eligible ctx x.1 <;> simp [improve]; split <;> simp
    · intro g i picked
      dsimp only at picked
      split at picked
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj picked)
        exact ⟨x.2,by simp⟩
      · obtain ⟨h,atIndex⟩ := valid g i picked
        have bound := (List.getElem?_eq_some_iff.mp atIndex).choose
        exact ⟨h,by rw [List.getElem?_append_left bound,atIndex]⟩

-- Model swap as two in-bounds writes, then truncate to the first row.
def keep (xs : List (K × H)) (i : Nat) :=
  match xs[0]?,xs[i]? with
  | some first,some selected => ((xs.set i first).set 0 selected).take 1
  | _,_ => []

theorem moved {xs : List (K × H)} {i : Nat} {row : K × H}
    (picked : xs[i]? = some row) : i < xs.length ∧ keep xs i = [row] := by
  refine ⟨(List.getElem?_eq_some_iff.mp picked).choose,?_⟩
  cases xs with
  | nil => simp at picked
  | cons x xs =>
    unfold keep
    rw [picked]
    cases i <;> rfl

def front (ctx : Context) (xs : List (K × H)) :=
  match (winner ctx xs).2 with
  | none => []
  | some (_,i) => keep xs i

theorem projection (ctx : Context) (xs : List (K × H)) :
    (front ctx xs).map Prod.fst = (scanOne ctx (xs.map Prod.fst)).toList ∧
    (∀ g i, (winner ctx xs).2 = some (g,i) →
      i < xs.length ∧ ∃ h, xs[i]? = some (g,h) ∧ front ctx xs = [(g,h)]) := by
  obtain ⟨_,model,valid⟩ := invariant ctx xs
  rw [← model]
  unfold front
  cases p : (winner ctx xs).2 with
  | none => simp
  | some pair =>
    obtain ⟨g,i⟩ := pair
    obtain ⟨h,found⟩ := valid g i p
    obtain ⟨bound,eq⟩ := moved found
    dsimp only
    rw [eq]
    refine ⟨rfl,?_⟩
    intro k j same
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj same)
    exact ⟨bound,h,found,rfl⟩

theorem prepared (ctx : Context) (xs : List (K × H)) (s : K × K)
    (budget : ctx.budget.val = 1)
    (dense : byteAt ((xs.map Prod.fst).foldl span s).1
      ((xs.map Prod.fst).foldl span s).2 < (xs.map Prod.fst).length)
    (fresh : scan ((xs.map Prod.fst).foldl span s).1 (fun _ => 0#u8) (xs.map Prod.fst) = ok true) :
    Success ctx (xs.map Prod.fst) ((front ctx xs).map Prod.fst) := by
  rw [(projection ctx xs).1]
  exact denseOne ctx _ s budget dense fresh


-- The protection predicate is pure for the duration of this scan.
-- Count a probe only when the current row can still beat the best
-- eligible key, including lower keys that turn out to be protected.
def guarded (ctx : Context) (s : State × Nat × Nat) (row : K × H) :
    State × Nat × Nat :=
  if s.1.2.all (fun p => decide (row.1.val < p.1.val)) then
    let next := if eligible ctx row.1 then some (row.1,s.1.1) else s.1.2
    ((s.1.1 + 1,next),s.2.1 + 1,s.2.2)
  else ((s.1.1 + 1,s.1.2),s.2.1,s.2.2 + 1)

def measured (ctx : Context) (xs : List (K × H)) :=
  xs.foldl (guarded ctx) ((0,none),0,0)

theorem guardedScan (ctx : Context) (xs : List (K × H)) :
    (measured ctx xs).1 = winner ctx xs ∧
    (measured ctx xs).2.1 + (measured ctx xs).2.2 = xs.length := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨rfl,rfl⟩
  | append_singleton xs x ih =>
    have stepEq : measured ctx (xs ++ [x]) = guarded ctx (measured ctx xs) x := by
      simp [measured]
    have next : winner ctx (xs ++ [x]) = step ctx (winner ctx xs) x := by
      simp [winner]
    rw [stepEq,next,← ih.1]
    have counts := ih.2
    unfold guarded step
    cases test : (measured ctx xs).1.2.all (fun p => decide (x.1.val < p.1.val)) <;>
      simp <;> omega

theorem probeBound (ctx : Context) (xs : List (K × H)) :
    (measured ctx xs).2.1 ≤ xs.length ∧
    ((measured ctx xs).2.2 > 0 → (measured ctx xs).2.1 < xs.length) := by
  have count := (guardedScan ctx xs).2
  omega

theorem guardedProjection (ctx : Context) (xs : List (K × H)) :
    (match (measured ctx xs).1.2 with
      | none => []
      | some (_,i) => keep xs i) = front ctx xs := by
  rw [(guardedScan ctx xs).1]
  rfl

end PersistCollectionsProofKernel.HistoryWinner
