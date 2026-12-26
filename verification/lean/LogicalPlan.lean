import JoinGraph

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Planner.Logical

-- Total columns abstract validated rows. Scalar functions can include
-- wrapping affine maps. No arithmetic rearrangement is assumed here.
abbrev Row := Nat → Int
abbrev Projection := Nat → Nat × (Int → Int)
abbrev Test := Nat × (Int → Bool)
abbrev Partition := List Row → List (List Row)

def project (f : Projection) (x : Row) : Row := fun i => (f i).2 (x (f i).1)
def test (p : Test) (x : Row) := p.2 (x p.1)
def cat (w : Nat) (x y : Row) : Row := fun i => if i < w then x i else y (i-w)

def equi (w a b : Nat) (xs ys : List Row) :=
  xs.flatMap fun x => (ys.filter fun y => decide (x a = y b)).map (cat w x)

theorem left_filter (w a b : Nat) (p : Test) (h : p.1 < w) (xs ys : List Row) :
    equi w a b (xs.filter (test p)) ys = (equi w a b xs ys).filter (test p) := by
  induction xs with
  | nil => simp [equi]
  | cons x xs ih =>
    unfold equi at *
    cases e : p.2 (x p.1) <;>
      simp [List.filter_map, Function.comp_def, test, cat, h, e] at ih ⊢ <;> exact ih

theorem right_filter (w a b : Nat) (p : Test) (h : ¬p.1 < w) (xs ys : List Row) :
    equi w a b xs (ys.filter (test (p.1-w,p.2))) =
      (equi w a b xs ys).filter (test p) := by
  simp [equi,List.filter_flatMap,List.filter_map,List.filter_filter,Function.comp_def,test,cat,h,Bool.and_comm]

inductive Plan where
  | source (rows : List Row)
  | restrict (q : Plan) (p : Test)
  | map (q : Plan) (f : Projection)
  | join (l r : Plan) (width a b : Nat)
  | fold (q : Plan) (groups : Partition) (initial : Row) (step : Row → Row → Row)

-- Global fold uses fun xs => [xs]. A grouped fold partitions first.
def eval : Plan → List Row
  | .source xs => xs
  | .restrict q p => (eval q).filter (test p)
  | .map q f => (eval q).map (project f)
  | .join l r w a b => equi w a b (eval l) (eval r)
  | .fold q groups init step => (groups (eval q)).map (fun xs => xs.foldl step init)

def push (q : Plan) (p : Test) : Plan :=
  match q with
  | .map base f => .map (push base ((f p.1).1,p.2 ∘ (f p.1).2)) f
  | .join l r w a b =>
    if p.1 < w then .join (push l p) r w a b
    else .join l (push r (p.1-w,p.2)) w a b
  | other => .restrict other p

theorem push_correct (q : Plan) (p : Test) :
    eval (push q p) = (eval q).filter (test p) := by
  induction q generalizing p with
  | map q f ih =>
    simp [push,eval,ih,List.filter_map,Function.comp_def,project,test]
    rfl
  | join l r w a b il ir =>
    by_cases h : p.1 < w
    · simp only [push,h,↓reduceIte,eval,il,left_filter w a b p h]
    · simp only [push,h,↓reduceIte,eval,ir,right_filter w a b p h]
  | _ => rfl

def fuse (q : Plan) (g : Projection) : Plan :=
  match q with
  | .map base f => .map base fun i =>
      let j := (g i).1
      ((f j).1, (g i).2 ∘ (f j).2)
  | other => .map other g

theorem fuse_correct (q : Plan) (g : Projection) :
    eval (fuse q g) = (eval q).map (project g) := by
  cases q <;> try rfl
  simp only [fuse,eval,List.map_map]
  rfl

def optimize : Plan → Plan
  | .source xs => .source xs
  | .restrict q p => push (optimize q) p
  | .map q f => fuse (optimize q) f
  | .join l r w a b => .join (optimize l) (optimize r) w a b
  | .fold q groups init step => .fold (optimize q) groups init step

theorem optimize_correct (q : Plan) : eval (optimize q) = eval q := by
  induction q <;> simp_all [optimize,eval,push_correct,fuse_correct]

-- A cost-based physical backend can be substituted at every join node.
abbrev Backend := Nat → Nat → Nat → List Row → List Row → List Row

def run (backend : Backend) : Plan → List Row
  | .source xs => xs
  | .restrict q p => (run backend q).filter (test p)
  | .map q f => (run backend q).map (project f)
  | .join l r w a b => backend w a b (run backend l) (run backend r)
  | .fold q groups init step =>
    (groups (run backend q)).map (fun xs => xs.foldl step init)

theorem run_correct (backend : Backend)
    (ok : ∀ w a b xs ys, backend w a b xs ys = equi w a b xs ys) (q : Plan) :
    run backend (optimize q) = eval q := by
  have he : backend = equi := by funext w a b xs ys; exact ok w a b xs ys
  have h : ∀ p, run equi p = eval p := by
    intro p
    induction p <;> simp_all [run,eval]
  rw [he,h,optimize_correct]

theorem pairs_concat (w a b : Nat) (xs ys : List Row) :
    (Joining.pairs xs ys (fun x y => decide (x a = y b))).map
      (fun pair => cat w pair.1 pair.2) = equi w a b xs ys := by
  simp [Joining.pairs,Joining.cross,equi,List.filter_flatMap,List.filter_map,
    List.map_flatMap,List.map_map,Function.comp_def]

open Classical

abbrev Estimates := Nat → Nat → List Row → List Row → JoinPlanning.Scores

def ordered (a b : Nat) (xs ys : List Row) :=
  JoinPlanning.sorted (fun x : Row => x a) xs ∧ JoinPlanning.sorted (fun y : Row => y b) ys

noncomputable def costed (scores : Estimates) (hash : Int → Nat) : Backend :=
  fun w a b xs ys =>
    let s := (JoinPlanning.eligible true (decide (ordered a b xs ys)) false
      (scores a b xs ys)).choose
    let pairs := JoinPlanning.execute (fun x : Row => x a) (fun y : Row => y b)
      xs ys (fun x y => decide (x a = y b)) hash s
    pairs.map fun pair => cat w pair.1 pair.2

theorem costed_correct (scores : Estimates) (hash : Int → Nat) (q : Plan) :
    run (costed scores hash) (optimize q) = eval q := by
  apply run_correct
  intro w a b xs ys
  have gate := (JoinPlanning.eligible true (decide (ordered a b xs ys)) false
      (scores a b xs ys)).choose_spec.2
  have step := JoinPlanning.equivalent (fun x : Row => x a) (fun y : Row => y b)
    xs ys (fun x y => decide (x a = y b)) hash gate (fun _ => rfl)
      (fun h => of_decide_eq_true (p := ordered a b xs ys) h)
  unfold costed
  dsimp only
  rw [step,pairs_concat]

/-- The fused coefficients agree on the 64-bit pattern even at overflow. -/
theorem affine_bits (x m b n c : UInt64) :
    (x * m + b) * n + c = x * (m * n) + (b * n + c) := by
  rw [UInt64.add_mul, UInt64.mul_assoc, UInt64.add_assoc]

/-- Adjacent restrictions can share one scan in the optimizer. -/
theorem tests_together (xs : List Row) (ps : List Test) (p : Test) :
    (xs.filter (fun r => ps.all (fun t => test t r))).filter (test p) =
      xs.filter (fun r => (ps ++ [p]).all (fun t => test t r)) := by
  simp [List.filter_filter,List.all_append,Bool.and_comm]

/-- Once a join region is represented by a graph, changing the tree
    preserves the entire surrounding expression, including aggregates. -/
theorem graph_context (n : Nat → Nat) (edges : Graph.Edges) (cols : List Nat)
    (p q : Graph.Tree) (hp : Graph.legal p) (hq : Graph.legal q)
    (same : Graph.slots p = Graph.slots q)
    (decode : List Nat → Row) (context : Plan → Plan)
    (scores : Estimates) (hash : Int → Nat) :
    run (costed scores hash) (optimize (context (.source ((Graph.output n edges cols p).map decode)))) =
    eval (context (.source ((Graph.output n edges cols q).map decode))) := by
  rw [costed_correct,Graph.same_ordered_output n edges cols p q hp hq same]

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Planner.Logical
