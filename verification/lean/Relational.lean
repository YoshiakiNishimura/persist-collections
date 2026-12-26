import EGraph
import LogicalPlan

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.Relational
open Planner Logical

variable {T K A : Type} [DecidableEq K]
variable (key : T → K) (init : A) (step : A → T → A)

/-- A missing group is distinct from a group whose aggregate is zero. -/
def advance (s : Option A) (x : T) := some (step (s.getD init) x)
def update (s : K → Option A) (x : T) (k : K) :=
  if key x = k then advance init step (s k) x else s k

theorem pointwise (xs : List T) (s : K → Option A) (k : K) :
    xs.foldl (update key init step) s k =
    (xs.filter (fun x => decide (key x = k))).foldl (advance init step) (s k) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : key x = k <;> simp [ih,update,h]

theorem nonempty (xs : List T) (s : Option A) :
    xs.foldl (advance init step) s =
    if xs.isEmpty then s else some (xs.foldl step (s.getD init)) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons,ih,List.isEmpty_cons, Bool.false_eq_true,↓reduceIte]
    cases xs <;> rfl

/-- keys is the common ascending enumeration of the key universe in the
    input snapshot. A filtered-out key produces no output row. -/
def materialize (keys : List K) (xs : List T) :=
  keys.filterMap fun k =>
    let vs := xs.filter (fun x => decide (key x = k))
    if vs.isEmpty then none else some (k, vs.foldl step init)

def stream (keys : List K) (xs : List T) :=
  let table := xs.foldl (update key init step) (fun _ => none)
  keys.filterMap fun k => (table k).map (fun a => (k,a))

theorem group_fold (keys : List K) (xs : List T) :
    stream key init step keys xs = materialize key init step keys xs := by
  simp only [stream,materialize]
  congr 1
  funext k
  rw [pointwise,nonempty]
  split <;> rfl

theorem key_push (keys : List K) (xs : List T) (p : K → Bool) :
    materialize key init step keys (xs.filter (fun x => p (key x))) =
    (materialize key init step keys xs).filter (fun pair => p pair.1) := by
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    have sub : (xs.filter (fun x => p (key x))).filter (fun x => decide (key x = k)) =
        if p k then xs.filter (fun x => decide (key x = k)) else [] := by
      rw [List.filter_filter]
      have he : (fun x => decide (key x = k) && p (key x)) = (fun x => decide (key x = k) && p k) := by
        funext x; by_cases h : key x = k <;> simp [h]
      rw [he]
      cases p k <;> simp
    unfold materialize at *
    simp only [List.filterMap_cons,sub]
    cases hk : p k <;> cases hv : (xs.filter (fun x => decide (key x = k))).isEmpty <;>
      simp only [hk,hv,List.isEmpty_nil,Bool.false_eq_true,↓reduceIte,List.filter_cons,ih]


theorem projected {U : Type} (f : U → T) (keys : List K) (xs : List U) :
    stream (key ∘ f) init (fun a x => step a (f x)) keys xs =
      materialize key init step keys (xs.map f) := by
  rw [group_fold]
  simp only [materialize,List.filter_map,List.isEmpty_map,List.foldl_map,Function.comp_def]

theorem swapped_legal {l r : Graph.Tree} (h : Graph.legal (.branch l r)) :
    Graph.legal (.branch r l) := by
  exact ⟨h.2.1,h.1,h.2.2.symm⟩

theorem rotated_legal {l m r : Graph.Tree} :
    Graph.legal (.branch (.branch l m) r) ↔ Graph.legal (.branch l (.branch m r)) := by
  simp only [Graph.legal,Graph.slots,Finset.disjoint_union_left,Finset.disjoint_union_right]
  tauto

theorem commute (l r : Graph.Tree) :
    Graph.slots (.branch l r) = Graph.slots (.branch r l) := by
  simp [Graph.slots,Finset.union_comm]

theorem associate (l m r : Graph.Tree) :
    Graph.slots (.branch (.branch l m) r) = Graph.slots (.branch l (.branch m r)) := by
  simp [Graph.slots,Finset.union_assoc]

/-- Equational closure under substitution in any deterministic parent.
    The same graph, slot coordinates and decoder are shared by both trees. -/
inductive Same : List Row → List Row → Prop where
  | refl (x) : Same x x
  | symm {x y} : Same x y → Same y x
  | chain {x y z} : Same x y → Same y z → Same x z
  | parent {x y} (op : List Row → List Row) : Same x y → Same (op x) (op y)
  | join (n : Nat → Nat) (edges : Graph.Edges) (cols : List Nat) (decode : List Nat → Row)
      (l r : Graph.Tree) (hl : Graph.legal l) (hr : Graph.legal r) (slots : Graph.slots l = Graph.slots r) :
      Same ((Graph.output n edges cols l).map decode) ((Graph.output n edges cols r).map decode)
  | fuseProjection (q : Plan) (f : Projection) : Same (eval (fuse q f)) ((eval q).map (project f))
  | pushFilter (q : Plan) (p : Test) :
      Same (eval (push q p)) ((eval q).filter (test p))
  | fuseFilters (xs : List Row) (ps : List Test) (p : Test) :
      Same ((xs.filter (fun r => ps.all (fun t => test t r))).filter (test p))
           (xs.filter (fun r => (ps ++ [p]).all (fun t => test t r)))
  | group (k : Row → Int) (ks : List Int) (z : Int) (s : Int → Row → Int)
      (encode : Int × Int → Row) (xs : List Row) (f : Row → Row) :
      Same ((stream (k ∘ f) z (fun a x => s a (f x)) ks xs).map encode)
           ((materialize k z s ks (xs.map f)).map encode)
  | having (k : Row → Int) (ks : List Int) (z : Int) (s : Int → Row → Int)
      (encode : Int × Int → Row) (xs : List Row) (p : Int → Bool) :
      Same ((materialize k z s ks (xs.filter (fun x => p (k x)))).map encode)
           (((materialize k z s ks xs).filter (fun pair => p pair.1)).map encode)
  | global (f : Row → Row) (xs : List Row) (z : Row) (s : Row → Row → Row) :
      Same [xs.foldl (fun a x => s a (f x)) z] [(xs.map f).foldl s z]

theorem sound {x y} (h : Same x y) : x = y := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | chain _ _ h k => exact h.trans k
  | parent _ _ ih => rw [ih]
  | join n edges cols decode l r hl hr slots =>
    rw [Graph.same_ordered_output n edges cols l r hl hr slots]
  | fuseProjection => exact fuse_correct _ _
  | pushFilter => exact push_correct _ _
  | fuseFilters => exact tests_together _ _ _
  | group => rw [projected]
  | having => rw [key_push]
  | global => rw [List.foldl_map]

theorem interchangeable {root a b} (left : Same root a) (right : Same root b) : a = b :=
  (sound left).symm.trans (sound right)

theorem extracted {E : Type} (run : E → List Row) (root : List Row)
    (es : List E) (ok : ∀ e ∈ es, Same root (run e))
    (score : E → Nat) (allowed : E → Bool) (winner : E)
    (picked : EGraph.extract score allowed es = some winner) :
    run winner = root ∧ allowed winner = true ∧
    ∀ q ∈ es, allowed q = true → score winner ≤ score q := by
  obtain ⟨mem,valid,best⟩ := EGraph.optimal score allowed es winner picked
  exact ⟨(sound (ok winner mem)).symm,valid,best⟩

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.Relational
