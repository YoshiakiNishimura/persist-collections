import Aeneas
import HistoryUnique

namespace PersistCollectionsProofKernel.HistoryDecimal
open Aeneas Aeneas.Std Result
open Maintenance.Allocator.Mutation.Recursive
open ReplicaDecimal HistoryNames HistoryPins

-- Reuse the extracted decimal step, stopping at the most significant digit.
def render : Nat → K → Result (List Std.U8)
  | 0,_ => ok []
  | fuel+1,n => do
    let (q,d) ← replica.generation_digit n
    if q = 0#u64 then ok [d] else
      let prefixDigits ← render fuel q
      ok (prefixDigits ++ [d])

private theorem digit (n : K) :
    ∃ p, replica.generation_digit n = ok p ∧
      p.1.val = n.val / 10 ∧ p.2.val = 48 + n.val % 10 := by
  have h : replica.generation_digit n ⦃ p => p.1.val = n.val / 10 ∧ p.2.val = 48 + n.val % 10 ⦄ := by
    unfold replica.generation_digit
    step
    step
    step
    step
    scalar_tac
  cases e : replica.generation_digit n <;> simp_all

theorem digits (fuel : Nat) (n : K) (pos : 0 < fuel) (fits : n.val < 10^fuel) :
    ∃ ds, render fuel n = ok ds ∧ 0 < ds.length ∧ ds.length ≤ fuel ∧
      (n.val ≠ 0 → (ds.headD 0#u8).val ≠ 48) ∧
      (n.val = 0 → ds.length = 1) ∧
      (∀ x ∈ ds, legal x) ∧ evalDigits ds 0 = n.val := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨⟨q,d⟩,call,hq,hd⟩ := digit n
    change q.val = n.val / 10 at hq
    change d.val = 48 + n.val % 10 at hd
    have good : legal d := by unfold legal; omega
    rw [pow_succ] at fits
    by_cases z : q = 0#u64
    · have zero : q.val = 0 := by rw [z]; rfl
      refine ⟨[d],by simp [render,call,z],by simp,by simp,?_,by simp,by simpa,?_⟩
      · change n.val ≠ 0 → d.val ≠ 48
        omega
      · simp only [evalDigits,List.foldl_cons,List.foldl_nil]; omega
    · have nz : q.val ≠ 0 := fun h => z (UScalar.eq_of_val_eq h)
      have p : 0 < fuel := by
        by_contra h
        have e : fuel = 0 := by omega
        rw [e,pow_zero] at fits
        omega
      obtain ⟨xs,run,len,bound,head,_,valid,eq⟩ := ih q p (by omega)
      refine ⟨xs ++ [d],by simp [render,call,z,run],by simp,by simpa,?_,by omega,?_,?_⟩
      · cases xs with
        | nil => simp at len
        | cons a rest => exact fun _ => head nz
      · simp only [List.mem_append,List.mem_singleton]; grind
      · unfold evalDigits at *
        rw [List.foldl_append,eq,List.foldl_cons,List.foldl_nil]
        omega

theorem canonicalName (g : K) :
    ∃ ds, render 20 g = ok ds ∧ canonical ds g := by
  have b := Planner.bound g
  unfold Planner.limit at b
  obtain ⟨ds,h,pos,len,head,zero,valid,eq⟩ :=
    digits 20 g (by decide) (by norm_num; omega)
  exact ⟨ds,h,pos,len,(em (g.val = 0)).imp zero head,valid,eq⟩

theorem roundtrip (g : K) (ds : Slice Std.U8) (h : render 20 g = ok ds.val) :
    history_gc.history_number Planner.Folding.source ds.val ds.len
      (ds.val.headD 0#u8) = ok (some g) := by
  obtain ⟨xs,call,canon⟩ := canonicalName g
  rw [h] at call
  simp at call
  exact (recognized ds g).mpr (call.symm ▸ canon)

-- Model only the initialized suffix. None signals fuel exhaustion or
-- decrementing the cursor past the beginning of the stack buffer.
def fill : Nat → K → Nat → List Std.U8 → Result (Option (Nat × List Std.U8))
  | 0,_,_,_ => ok none
  | _+1,_,0,_ => ok none
  | fuel+1,n,start+1,tail => do
    let (q,d) ← replica.generation_digit n
    if q = 0#u64 then ok (some (start,d::tail))
    else fill fuel q start (d::tail)

theorem fill_spec (fuel : Nat) (n : K) (pos : 0 < fuel) (fits : n.val < 10^fuel)
    (start : Nat) (room : fuel ≤ start) (tail : List Std.U8) :
    ∃ ds offset, render fuel n = ok ds ∧ offset + ds.length = start ∧
      fill fuel n start tail = ok (some (offset,ds ++ tail)) := by
  induction fuel generalizing n start tail with
  | zero => omega
  | succ fuel ih =>
    cases start with
    | zero => omega
    | succ start =>
      obtain ⟨⟨q,d⟩,call,hq,_⟩ := digit n
      change q.val = n.val / 10 at hq
      by_cases z : q = 0#u64
      · exact ⟨[d],start,by simp [render,call,z],rfl,by simp [fill,call,z]⟩
      · have nz : q.val ≠ 0 := fun h => z (UScalar.eq_of_val_eq h)
        rw [pow_succ] at fits
        have p : 0 < fuel := by
          by_contra h
          rw [show fuel = 0 by omega,pow_zero] at fits
          omega
        obtain ⟨xs,i,out,idx,run⟩ := ih q p (by omega) start (by omega) (d::tail)
        exact ⟨xs ++ [d],i,by simp [render,call,z,out],by simp [← Nat.add_assoc,idx],
          by simp [fill,call,z,run]⟩

def suffix (pin : Bool) : List Std.U8 :=
  if pin then [46#u8,112#u8,105#u8,110#u8]
  else [46#u8,100#u8,101#u8,108#u8,116#u8,97#u8]

theorem fileName (g : K) (pin : Bool) :
    ∃ ds offset, canonical ds g ∧ offset + (ds ++ suffix pin).length = 26 ∧
      fill 20 g (26 - (suffix pin).length) (suffix pin) =
        ok (some (offset,ds ++ suffix pin)) := by
  have b := Planner.bound g
  unfold Planner.limit at b
  have len : (suffix pin).length ≤ 6 := by cases pin <;> decide
  obtain ⟨ds,i,out,idx,run⟩ := fill_spec 20 g (by decide) (by norm_num; omega)
    (26 - (suffix pin).length) (by omega) (suffix pin)
  obtain ⟨xs,call,canon⟩ := canonicalName g
  rw [out] at call
  simp at call
  exact ⟨ds,i,call.symm ▸ canon,by rw [List.length_append]; omega,run⟩

theorem parsedFile (g : K) (pin : Bool) (ds : Slice Std.U8) (i : Nat)
    (out : fill 20 g (26 - (suffix pin).length) (suffix pin) =
      ok (some (i,ds.val ++ suffix pin))) :
    history_gc.history_number Planner.Folding.source ds.val ds.len
      (ds.val.headD 0#u8) = ok (some g) := by
  obtain ⟨xs,_,canon,_,call⟩ := fileName g pin
  rw [out] at call
  simp at call
  exact (recognized ds g).mpr (call.2.symm ▸ canon)

-- Keep the first dot with the suffix, so a missing dot leaves an empty suffix.
def splitName : List Std.U8 → List Std.U8 × List Std.U8
  | [] => ([],[])
  | b::bs => if b = 46#u8 then ([],b::bs)
    else (b::(splitName bs).1,(splitName bs).2)

theorem reassemble (xs : List Std.U8) :
    (splitName xs).1 ++ (splitName xs).2 = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [splitName]; split <;> simp [ih]

theorem separate (ds : List Std.U8) (legalDigits : ∀ d ∈ ds, legal d) (pin : Bool) :
    splitName (ds ++ suffix pin) = (ds,suffix pin) := by
  induction ds with
  | nil => cases pin <;> rfl
  | cons d ds ih =>
    have ne : d ≠ 46#u8 := by
      intro h
      have lo := (legalDigits d (by simp)).1
      rw [h] at lo
      exact (by decide : ¬ 48 ≤ (46#u8).val) lo
    simp [splitName,ne,ih (fun x hx => legalDigits x (by simp [hx]))]

def parseName (bytes : List Std.U8) (pin : Bool) (stem : Slice Std.U8) :=
  if splitName bytes = (stem.val,suffix pin) then
    history_gc.history_number Planner.Folding.source stem.val stem.len (stem.val.headD 0#u8)
  else ok none

theorem exactName (bytes : List Std.U8) (pin : Bool) (stem : Slice Std.U8) (g : K) :
    parseName bytes pin stem = ok (some g) ↔
      bytes = stem.val ++ suffix pin ∧
      ∃ i, fill 20 g (26 - (suffix pin).length) (suffix pin) = ok (some (i,bytes)) := by
  constructor
  · unfold parseName
    split
    next h =>
      intro parsed
      have canon := (recognized stem g).mp parsed
      obtain ⟨xs,i,other,_,call⟩ := fileName g pin
      have eq := reassemble bytes
      rw [h] at eq
      refine ⟨eq.symm,i,?_⟩
      rw [HistoryUnique.unique other canon] at call
      exact eq ▸ call
    next => simp
  · rintro ⟨rfl,i,out⟩
    have parsed := parsedFile g pin stem i out
    have canon := (recognized stem g).mp parsed
    rw [parseName,ite_eq_left (separate _ canon.2.2.2.1 pin),parsed]

-- A successful suffix match gives the prefix and the literal suffix.
-- Decimal recognition excludes embedded separators in that prefix.
theorem suffixExact (bytes : List Std.U8) (pin : Bool) (stem : Slice Std.U8) (g : K) :
    (bytes = stem.val ++ suffix pin ∧
      history_gc.history_number Planner.Folding.source stem.val stem.len (stem.val.headD 0#u8)
        = ok (some g)) ↔ parseName bytes pin stem = ok (some g) := by
  constructor
  · rintro ⟨rfl, parsed⟩
    have canon := (recognized stem g).mp parsed
    rw [parseName, ite_eq_left (separate _ canon.2.2.2.1 pin), parsed]
  · intro parsed
    obtain ⟨rfl, i, out⟩ := (exactName bytes pin stem g).mp parsed
    exact ⟨rfl, parsedFile g pin stem i out⟩

theorem unambiguous {bytes p q a b g h}
    (x : parseName bytes p a = ok (some g)) (y : parseName bytes q b = ok (some h)) :
    p = q ∧ g = h := by
  unfold parseName at x y
  split at x <;> split at y <;> simp_all only [recognized] <;> try grind
  apply And.intro
  · cases p <;> cases q <;> simp_all [suffix]
  · apply UScalar.eq_of_val_eq
    unfold canonical at *
    grind

-- Storing only generation IDs preserves every selected pin or delta name in order.
theorem candidateNames (pin : Bool) (xs : List (K × List Std.U8)) (renderName : K → List Std.U8)
    (parsed : ∀ x ∈ xs, ∃ stem, parseName x.2 pin stem = ok (some x.1))
    (formatted : ∀ g, ∃ i, fill 20 g (26 - (suffix pin).length) (suffix pin) =
      ok (some (i, renderName g))) :
    (xs.map Prod.fst).map renderName = xs.map Prod.snd := by
  rw [List.map_map]
  apply List.map_congr_left
  intro x hx
  obtain ⟨stem, h⟩ := parsed x hx
  obtain ⟨i, hi⟩ := ((exactName _ _ _ _).mp h).2
  obtain ⟨j, hj⟩ := formatted x.1
  rw [hi] at hj
  simp at hj
  exact hj.2.symm

-- Storing only generation IDs preserves every selected pin name in order.
theorem cleanupNames (xs : List (K × List Std.U8)) (renderPin : K → List Std.U8)
    (parsed : ∀ x ∈ xs, ∃ stem, parseName x.2 true stem = ok (some x.1))
    (formatted : ∀ g, ∃ i, fill 20 g (26 - (suffix true).length) (suffix true) =
      ok (some (i, renderPin g))) :
    (xs.map Prod.fst).map renderPin = xs.map Prod.snd := by
  exact candidateNames true xs renderPin parsed formatted

-- Borrowing names within one directory buffer preserves the ordered
-- candidate stream when the same entries and file types are observed.
theorem directoryChunks {Entry Name : Type} (chunks : List (List Entry))
    (borrowed owned : Entry → Option Name)
    (same : ∀ e ∈ chunks.flatten, borrowed e = owned e) :
    (chunks.map (fun chunk => chunk.filterMap borrowed)).flatten =
      chunks.flatten.filterMap owned := by
  induction chunks with
  | nil => rfl
  | cons chunk rest ih =>
    simp only [List.flatten_cons, List.map_cons, List.filterMap_append]
    rw [ih (fun e he => same e (by simp [he]))]
    have h : chunk.filterMap borrowed = chunk.filterMap owned := by
      apply List.filterMap_congr
      intro e he
      exact same e (by simp [he])
    rw [h]

-- The byte parser admits only ASCII digits before an exact ASCII suffix.
theorem asciiStem (stem : Slice Std.U8) (g : K)
    (parsed : history_gc.history_number Planner.Folding.source stem.val stem.len
      (stem.val.headD 0#u8) = ok (some g)) :
    ∀ x ∈ stem.val, x.val < 128 := by
  intro x hx
  have digit := ((recognized stem g).mp parsed).2.2.2.1 x hx
  exact Nat.lt_of_le_of_lt digit.2 (by decide)

end PersistCollectionsProofKernel.HistoryDecimal
