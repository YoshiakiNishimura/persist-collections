import Rewrite

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.EGraph
open scoped Classical

inductive Rule where
  | exchange | fuseRestrict | fuseMapFold

/-- Extensional interpretation of a mask of predicate occurrences. -/
abbrev Mask := Nat → Prop
def empty : Mask := fun _ => False
def add (m : Mask) (i : Nat) : Mask := fun j => m j ∨ j = i

/-- Inference closure of row edges. Starting with any subset of seed edges
    and firing any subset of these rules is sound, even before saturation. -/
inductive Edge (rules : Rule → Prop) (independent : Nat → Prop) :
    Mask → List Nat → Mask → Prop where
  | seed (m i) : Edge rules independent m [i] (add m i)
  | fuse {a b c p q} : rules .fuseRestrict →
      Edge rules independent a p b → Edge rules independent b q c →
      Edge rules independent a (p ++ q) c
  | swap {a b c i j} : rules .exchange → independent i → independent j →
      Edge rules independent a [i] b → Edge rules independent b [j] c →
      Edge rules independent (add a j) [i] c

variable {rules indep} {a b : Mask} {g : List Nat}

theorem edge_mask (h : Edge rules indep a g b) (k : Nat) :
    b k ↔ a k ∨ k ∈ g := by
  induction h with
  | seed => simp [add]
  | fuse _ _ _ left right => rw [right,left,List.mem_append,or_assoc]
  | swap _ _ _ _ _ left right =>
    rw [right,left]
    simp only [add,List.mem_singleton]
    tauto

/-- A parent points to a class, so any derivation of its child may be reused. -/
inductive Rows (rules : Rule → Prop) (indep : Nat → Prop) :
    Mask → List (List Nat) → Prop where
  | input : Rows rules indep empty []
  | restrict {child group parent rest} :
      Edge rules indep child group parent → Rows rules indep child rest →
      Rows rules indep parent (group :: rest)

variable {T U A : Type} (test : Nat → T → Bool) (xs : List T)

def eval : List (List Nat) → List T
  | [] => xs
  | group::rest => (eval rest).filter (fun x => group.all (fun i => test i x))

noncomputable def meaning (m : Mask) :=
  xs.filter (fun x => decide (∀ i, m i → test i x = true))

theorem rows_eq {groups} (h : Rows rules indep a groups) :
    eval test xs groups = meaning test xs a := by
  induction h with
  | input => simp [eval,meaning,empty]
  | @restrict child group parent rest edge _ ih =>
    rw [eval,ih]
    unfold meaning
    rw [List.filter_filter]
    congr 1
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,edge_mask edge]
    grind

structure Expr (rules : Rule → Prop) (indep : Nat → Prop) (root : Mask) where
  groups : List (List Nat)
  path : Rows rules indep root groups
  fused : Bool
  enabled : fused = true → rules .fuseMapFold

variable (project : T → U) (init : A) (step : A → U → A)

def execute (e : Expr rules indep a) :=
  let ys := eval test xs e.groups
  if e.fused then ys.foldl (fun acc x => step acc (project x)) init
  else (ys.map project).foldl step init

theorem sound (e : Expr rules indep a) :
    execute test xs project init step e =
      ((meaning test xs a).map project).foldl step init := by
  simp [execute,rows_eq test xs e.path,List.foldl_map]

theorem interchangeable {r s i j} (e : Expr r i a) (f : Expr s j a) :
    execute test xs project init step e = execute test xs project init step f := by
  rw [sound,sound]


/- A saturated whole-plan score may include non-additive penalties.
    The strict comparison keeps the first expression on ties. -/
variable {E : Type} (score : E → Nat)
def pick (p q : E) := if score q < score p then q else p

theorem minimum (p : E) (ps : List E) :
    ps.foldl (pick score) p ∈ p::ps ∧
    ∀ q ∈ p::ps, score (ps.foldl (pick score) p) ≤ score q := by
  induction ps generalizing p with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons]
    obtain ⟨mem,le⟩ := ih (pick score p x)
    have h := le _ List.mem_cons_self
    have both : score (pick score p x) ≤ score p ∧ score (pick score p x) ≤ score x := by
      unfold pick
      split <;> omega
    constructor
    · rcases List.mem_cons.mp mem with e | e
      · rw [e]; unfold pick; split <;> simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)
    · intro q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | rfl | hq
      · exact Nat.le_trans h both.1
      · exact Nat.le_trans h both.2
      · exact le _ (List.mem_cons_of_mem _ hq)

def extract (allowed : E → Bool) (es : List E) : Option E :=
  match es.filter allowed with
  | [] => none
  | x::xs => some (xs.foldl (pick score) x)

theorem optimal (allowed : E → Bool) (es : List E) (winner : E)
    (h : extract score allowed es = some winner) :
    winner ∈ es ∧ allowed winner = true ∧
    ∀ q ∈ es, allowed q = true → score winner ≤ score q := by
  unfold extract at h
  cases eq : es.filter allowed with
  | nil => simp [eq] at h
  | cons x xs =>
    simp only [eq,Option.some.injEq] at h
    subst winner
    have best := minimum score x xs
    rw [← eq] at best
    exact ⟨(List.mem_filter.mp best.1).1,(List.mem_filter.mp best.1).2,
      fun q hq ha => best.2 q (List.mem_filter.mpr ⟨hq,ha⟩)⟩

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.EGraph
