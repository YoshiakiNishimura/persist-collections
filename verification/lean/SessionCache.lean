import SessionRead

namespace PersistCollectionsProofKernel.SessionCache
open Aeneas Aeneas.Std Result

def action (p b n u q : Nat) : CacheAction :=
  if p = 0 ∨ b < q then .Bypass else if p ≤ n ∨ b < u + q then .Evict else .Admit

theorem exactAction (p b n u q : Std.Usize) :
    cache_action p b n u q = ok (action p.val b.val n.val u.val q.val) := by
  unfold cache_action
  split
  next h => subst p; simp [action]
  next hp =>
    have pos : p.val ≠ 0 := fun h => hp (UScalar.eq_of_val_eq h)
    split
    next h => change b.val < q.val at h; simp [action,h]
    next h =>
      change ¬ b.val < q.val at h
      split
      next full => change p.val ≤ n.val at full; simp [action, h,pos,full]
      next room =>
        change ¬p.val ≤ n.val at room
        have sub := UScalar.sub_spec (x := b) (y := q) (by omega)
        cases e : b - q with
        | ret z =>
          rw [e] at sub
          simp at sub
          have val : z.val = b.val - q.val := sub.1
          by_cases hu : u > z
          · have lt : z.val < u.val := hu
            have over : b.val < u.val + q.val := by omega
            simp [action,h,pos,room,over,lt]
          · change ¬ z.val < u.val at hu
            have enough : ¬b.val < u.val + q.val := by omega
            simp [action,h,pos,room,enough]; omega
        | _ => rw [e] at sub; simp at sub

def fits (p b q : Nat) (xs : List Nat) : Prop := xs.length < p ∧ xs.sum + q ≤ b

def evictions (p b q : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => match action p b (x::xs).length (x::xs).sum q with
    | .Evict => evictions p b q xs + 1
    | _ => 0

theorem minimal (p b q : Nat) (xs : List Nat) (pos : 0 < p) (small : q ≤ b) :
    let k := evictions p b q xs
    k ≤ xs.length ∧ fits p b q (xs.drop k) ∧ ∀ i, i < k → ¬fits p b q (xs.drop i) := by
  induction xs with
  | nil => simp [evictions, fits,pos,small]
  | cons x xs ih =>
    dsimp only
    have enabled : ¬ (p = 0 ∨ b < q) := by omega
    by_cases full : p ≤ (x::xs).length ∨ b < (x::xs).sum + q
    · rw [evictions]
      simp only [action, ite_eq_right enabled, ite_eq_left full]
      obtain ⟨bound,ok,least⟩ := ih
      refine ⟨by simp [bound],by simpa using ok,?_⟩
      intro i hi
      cases i with
      | zero => rw [List.drop_zero]; unfold fits; omega
      | succ j => exact least j (by omega)
    · rw [evictions]
      simp only [action, ite_eq_right enabled, ite_eq_right full,List.drop_zero]
      unfold fits
      exact ⟨Nat.zero_le _, by omega, fun i hi => by omega⟩

def admit (p b : Nat) (xs : List Nat) (q : Nat) :=
  if p = 0 ∨ b < q then xs else xs.drop (evictions p b q xs) ++ [q]

def bounded (p b : Nat) (xs : List Nat) := xs.length ≤ p ∧ xs.sum ≤ b

theorem boundedSteps (p b : Nat) (xs qs : List Nat) (h : bounded p b xs) :
    bounded p b (qs.foldl (admit p b) xs) := by
  induction qs generalizing xs with
  | nil => exact h
  | cons q qs ih =>
    apply ih
    unfold admit
    split
    · exact h
    next guard =>
      have fit := (minimal p b q xs (by omega) (by omega)).2.1
      unfold fits at fit
      simp only [bounded,List.length_append,List.length_cons,List.length_nil,List.sum_append,List.sum_cons,List.sum_nil]
      omega

-- Extensional address → charge map. The FIFO lists its entire domain.
abbrev Charges := Nat → Option Nat
def aligned (keys : List Nat) (m : Charges) :=
  keys.Nodup ∧ ∀ a, m a ≠ none ↔ a ∈ keys

def trim : Nat → List Nat → Charges → Charges
  | 0, _, m => m
  | _+1, [], m => m
  | k+1, a::xs, m => trim k xs (fun i => if i = a then none else m i)

theorem trimSpec (k : Nat) (xs : List Nat) (m : Charges) (h : aligned xs m) :
    aligned (xs.drop k) (trim k xs m) ∧ ∀ i ∈ xs.drop k, trim k xs m i = m i := by
  induction k generalizing xs m with
  | zero => exact ⟨h,fun _ _ => rfl⟩
  | succ k ih =>
    cases xs with
    | nil => simp [trim,h]
    | cons a xs =>
      obtain ⟨fresh,nd⟩ := List.nodup_cons.mp h.1
      let rest : Charges := fun i => if i = a then none else m i
      have hr : aligned xs rest := by
        refine ⟨nd, fun i => ?_⟩
        by_cases e : i = a
        · simp [rest,e,fresh]
        · simp [rest,e,h.2]
      obtain ⟨ok,eq⟩ := ih xs rest hr
      refine ⟨ok,fun i hi => ?_⟩
      change trim k xs rest i = m i
      rw [eq i hi]
      have ne : i ≠ a := by
        intro e
        subst i
        exact fresh (List.mem_of_mem_drop hi)
      simp [rest, ne]

def sizes (m : Charges) (xs : List Nat) := xs.map (fun i => (m i).getD 0)

theorem insertSpec (xs : List Nat) (m : Charges) (h : aligned xs m)
    (a q k : Nat) (miss : m a = none) :
    let ys := xs.drop k
    let newMap : Charges := fun i => if i = a then some q else trim k xs m i
    aligned (ys ++ [a]) newMap ∧ sizes newMap (ys ++ [a]) = (sizes m xs).drop k ++ [q] := by
  obtain ⟨ok,eq⟩ := trimSpec k xs m h
  have fresh : a ∉ xs.drop k := fun ha => (h.2 a).mpr (List.mem_of_mem_drop ha) miss
  dsimp only
  constructor
  · constructor
    · simp [List.nodup_append,ok.1]
      exact fun i hi e => fresh (e ▸ hi)
    · intro i
      by_cases e : i = a
      · simp [e]
      · simp [e,ok.2]
  · simp only [sizes,List.map_append,List.map_cons,List.map_nil,ite_true,Option.getD_some,
      ← List.map_drop]
    congr 1
    apply List.map_congr_left
    intro i hi
    have ne : i ≠ a := fun e => fresh (e ▸ hi)
    simp [ne,eq i hi]

theorem missBound (p b : Nat) (xs : List Nat) (m : Charges) (h : aligned xs m)
    (a q : Nat) (miss : m a = none) (prior : bounded p b (sizes m xs))
    (enabled : 0 < p) (small : q ≤ b) :
    let k := evictions p b q (sizes m xs)
    let keys := xs.drop k ++ [a]
    let next : Charges := fun i => if i = a then some q else trim k xs m i
    aligned keys next ∧ keys.length ≤ p ∧ (sizes next keys).sum ≤ b := by
  obtain ⟨ok,eq⟩ := insertSpec xs m h a q (evictions p b q (sizes m xs)) miss
  have bound := boundedSteps p b (sizes m xs) [q] prior
  have guard : ¬ (p = 0 ∨ b < q) := by omega
  simp only [List.foldl_cons,List.foldl_nil,admit,ite_eq_right guard,← eq] at bound
  refine ⟨ok,?_,bound.2⟩
  simpa [sizes] using bound.1

end PersistCollectionsProofKernel.SessionCache
