import HistoryMarked
import HistoryMarkWindow

namespace PersistCollectionsProofKernel.HistoryAvailability
open Aeneas Aeneas.Std Result HistoryLinks HistoryCounts

-- A failed growth never exposes the partially populated vector.
def gather (ready : List Nat → Nat → Bool) : List Nat → List Nat → Option (List Nat)
  | [], acc => some acc
  | id::ids, acc =>
    if ready acc id then gather ready ids (acc ++ [id]) else none

theorem gathered (ready : List Nat → Nat → Bool) (ids acc : List Nat) :
    gather ready ids acc = none ∨ gather ready ids acc = some (acc ++ ids) := by
  induction ids generalizing acc with
  | nil => simp [gather]
  | cons id ids ih =>
    rw [gather]
    split
    · simpa using ih (acc ++ [id])
    · exact Or.inl rfl

-- sort_unstable supplies an ordered permutation. Deduplication preserves
-- its membership and order, regardless of the original directory order.
structure Packed (ids : List Nat) (p : Slice K) : Prop where
  exactKeys : ∃ sorted : List Nat, sorted.Perm ids ∧
    sorted.Pairwise (· ≤ ·) ∧ roots p = sorted.dedup
  room : p.val.length + 1 < 2 ^ UScalarTy.Usize.numBits

theorem probe {ids : List Nat} {p : Slice K} (pack : Packed ids p) (g : K) :
    history_gc.marked p g = ok (decide (g.val ∈ ids)) := by
  obtain ⟨sorted,perm,order,eq⟩ := pack.exactKeys
  have asc : (roots p).Pairwise (· ≤ ·) := by
    rw [eq]
    exact order.sublist (List.dedup_sublist sorted)
  rw [HistoryMarked.exactMembership p g asc pack.room]
  simp [eq,perm.mem_iff]

theorem gatheredProbe {ids out : List Nat} {p : Slice K}
    {ready : List Nat → Nat → Bool} (done : gather ready ids [] = some out)
    (pack : Packed out p) (g : K) :
    history_gc.marked p g = ok (decide (g.val ∈ ids)) := by
  rcases gathered ready ids [] with failure | success
  · rw [failure] at done; contradiction
  rw [success] at done
  cases done
  exact probe pack g

def checkedRead (read : Node → Option Node) (has : K → Bool) (x : Node) :=
  (read x).filter fun y => has y.generation

theorem implements {ids out : List Nat} {p : Slice K}
    {ready : List Nat → Nat → Bool} (done : gather ready ids [] = some out)
    (pack : Packed out p) (has : K → Bool)
    (exec : ∀ g, history_gc.marked p g = ok (has g)) :
    has = fun g => ids.contains g.val := by
  funext g
  have step := exec g
  rw [gatheredProbe done pack] at step
  simp at step
  simp [← step]

open HistoryMarkWindow

theorem packedWalk {ids out : List Nat} {p : Slice K}
    {ready : List Nat → Nat → Bool} (read : Node → Option Node) (stop : K) (x : Node)
    (done : gather ready (window stop.val x.generation.val ids) [] = some out)
    (pack : Packed out p) (has : K → Bool)
    (exec : ∀ g, history_gc.marked p g = ok (has g)) :
    walk (checkedRead read has) stop x = walk (available read ids) stop x := by
  rw [implements done pack has exec]
  exact sameWalk read ids stop _ x (le_refl _)

-- The Vec tail is the head of this descending list.
def trim (g : Nat) : List Nat → List Nat
  | [] => []
  | k::ks => if g < k then trim g ks else k::ks

theorem trimSpec (g : Nat) (ks : List Nat) (order : ks.Pairwise (· ≥ ·)) :
    (trim g ks).Pairwise (· ≥ ·) ∧
    (∀ h ≤ g, h ∈ trim g ks ↔ h ∈ ks) ∧
    ((trim g ks).head? = some g ↔ g ∈ ks) := by
  induction ks with
  | nil => simp [trim]
  | cons k ks ih =>
    obtain ⟨bound,tail⟩ := List.pairwise_cons.mp order
    by_cases gt : g < k
    · obtain ⟨sorted,kept,hit⟩ := ih tail
      rw [trim,ite_eq_left gt]
      refine ⟨sorted,fun h le => ?_,?_⟩
      · simp [kept h le,show h ≠ k by omega]
      · simp [hit,show g ≠ k by omega]
    · rw [trim,ite_eq_right gt]
      refine ⟨order,fun _ _ => Iff.rfl,?_⟩
      simp only [List.head?_cons,Option.some.injEq,List.mem_cons]
      constructor
      · exact fun eq => Or.inl eq.symm
      · rintro (eq | mem)
        · exact eq.symm
        · have := bound g mem
          omega

def probes : List Nat → List Nat → List Bool
  | [], _ => []
  | g::gs, ks =>
    let rest := trim g ks
    decide (rest.head? = some g) :: probes gs rest

theorem replay (gs ks : List Nat) (desc : gs.Pairwise (· > ·))
    (order : ks.Pairwise (· ≥ ·)) :
    probes gs ks = gs.map fun g => decide (g ∈ ks) := by
  induction gs generalizing ks with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨bound,tail⟩ := List.pairwise_cons.mp desc
    obtain ⟨sorted,kept,hit⟩ := trimSpec g ks order
    rw [probes,List.map_cons,ih _ tail sorted]
    congr 1
    · simp [hit]
    · exact List.map_congr_left (fun h mem => by simp [kept h (Nat.le_of_lt (bound h mem))])

-- The checked link walk supplies the descending order. Each cursor answer
-- equals the old extracted binary search on the untouched candidate slice.
theorem walkProbes {read : Node → Option Node} {stop : K} {x last : Node}
    (ls : List K) (done : walk read stop x = some (last,ls.map UScalar.val))
    {ids : List Nat} {p : Slice K} (pack : Packed ids p) :
    List.Forall₂ (fun g b => history_gc.marked p g = ok b)
      ls (probes (ls.map UScalar.val) (roots p).reverse) := by
  obtain ⟨sorted,perm,order,eq⟩ := pack.exactKeys
  have desc : (roots p).reverse.Pairwise (· ≥ ·) := by
    rw [List.pairwise_reverse,eq]
    exact order.sublist (List.dedup_sublist sorted)
  rw [replay _ _ (walk_spec _ _ _ _ _ done).2.1 desc,List.map_map]
  clear done
  induction ls with
  | nil => exact .nil
  | cons g gs ih =>
    exact .cons (by simp [Function.comp,probe pack,eq,perm.mem_iff]) ih

end PersistCollectionsProofKernel.HistoryAvailability
