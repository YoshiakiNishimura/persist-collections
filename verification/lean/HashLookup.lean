import Statistics

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.HashLookup
open PersistCollections SearchStrategy

abbrev Index := String → List Row

def push (idx : Index) (r : Row) : Index :=
  fun t => if r.text == t then idx t ++ [r] else idx t

def build (rows : List Row) : Index := rows.foldl push (fun _ => [])

theorem append_postings (rows : List Row) (idx : Index) (t : String) :
    rows.foldl push idx t = idx t ++ rows.filter (fun r => r.text == t) := by
  induction rows generalizing idx with
  | nil => simp
  | cons r rs ih =>
    rw [List.foldl_cons, ih]
    cases h : (r.text == t) <;> simp [List.filter, push, h]

theorem postings_correct (rows : List Row) (t : String) :
    build rows t = rows.filter (fun r => r.text == t) := by
  simp [build, append_postings]

def key : Predicate → Option String
  | .idBetween _ => none
  | .textEq t => some t
  | .and a b => (key a).orElse (fun _ => key b)

theorem key_sound (p : Predicate) (r : Row) (t : String)
    (hit : p.eval r = true) (found : key p = some t) : (r.text == t) = true := by
  induction p with
  | idBetween => contradiction
  | textEq s =>
    simp [key] at found
    subst s
    exact hit
  | and a b ha hb =>
    simp only [Predicate.eval, Bool.and_eq_true] at hit
    cases h : key a with
    | none => exact hb hit.2 (by simpa [key,h] using found)
    | some s => exact ha hit.1 (by simpa [key,h] using found)

def hashPlan (rows : List Row) (p : Predicate) : Plan rows p :=
  match h : key p with
  | none => fullScan rows p
  | some t => ⟨build rows t, fun r => r.text == t, postings_correct rows t,
      fun r _ hit => key_sound p r t hit h⟩

inductive Path where
  | scan | ordered | hash

def choose (n : Nat) (r h : Option Nat) : Path :=
  if h.getD n < min n (r.getD n) then .hash
  else if r.getD n < n then .ordered else .scan

variable {rows : List Row} (p : Predicate) (bounded : ∀ r ∈ rows, r.id ≤ maxId)

def run (path : Path) := match path with
  | .scan => execute (fullScan rows p)
  | .ordered => execute (orderedRange rows p bounded)
  | .hash => execute (hashPlan rows p)

theorem path_correct (path : Path) : run p bounded path = restrict rows p := by
  cases path <;> exact correct _

theorem all_equal (a b : Path) : run p bounded a = run p bounded b :=
  (path_correct p bounded a).trans (path_correct p bounded b).symm

theorem auto_correct (rangeWork hashWork : Option Nat) :
    run p bounded (choose rows.length rangeWork hashWork) = restrict rows p :=
  path_correct p bounded _

theorem stale_safe (r h rNew hNew : Option Nat) :
    run p bounded (choose rows.length r h) = run p bounded (choose rows.length rNew hNew) :=
  all_equal p bounded _ _

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.HashLookup
