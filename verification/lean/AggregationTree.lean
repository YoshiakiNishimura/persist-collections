import Incremental

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Planner.Aggregation
open FunctionLaws

variable {A S : Type} (m : Reduction S) (lift : A → S)

inductive Tree (A S : Type) where
  | empty
  | leaf (x : A)
  | fork (size : Nat) (cache : S) (l r : Tree A S)

def size : Tree A S → Nat
  | .empty => 0
  | .leaf _ => 1
  | .fork n _ _ _ => n

def total : Tree A S → S
  | .empty => m.unit
  | .leaf x => lift x
  | .fork _ v _ _ => v

def full (xs : List A) := (xs.map lift).foldl m.op m.unit

/-- Every internal cache and every routing count is correct. -/
inductive Models : Tree A S → List A → Prop where
  | empty : Models .empty []
  | leaf (x : A) : Models (.leaf x) [x]
  | fork {l r xs ys} : Models l xs → Models r ys →
      Models (.fork (xs ++ ys).length (full m lift (xs ++ ys)) l r) (xs ++ ys)

variable {l r t : Tree A S} {xs ys : List A}

theorem cached (h : Models m lift t xs) :
    size t = xs.length ∧ total m lift t = full m lift xs := by
  cases h <;> simp [size,total,full,m.left]

def branch (l r : Tree A S) :=
  Tree.fork (size l + size r) (m.op (total m lift l) (total m lift r)) l r

theorem make (hl : Models m lift l xs) (hr : Models m lift r ys) :
    Models m lift (branch m lift l r) (xs ++ ys) := by
  unfold branch
  obtain ⟨a,b⟩ := cached m lift hl
  obtain ⟨c,d⟩ := cached m lift hr
  have eq : m.op (full m lift xs) (full m lift ys) = full m lift (xs ++ ys) := by
    simp only [full,List.map_append,blocks]
  rw [a,b,c,d,eq,← List.length_append]
  exact .fork hl hr

/-- Arbitrary rotation choice abstracts the height heuristic. A double
    rotation first rotates the heavy child and then its parent. -/
inductive Turn where
  | stay | left | right | leftRight | rightLeft

def right (l r : Tree A S) :=
  match l with
  | .fork _ _ a b => branch m lift a (branch m lift b r)
  | _ => branch m lift l r

def left (l r : Tree A S) :=
  match r with
  | .fork _ _ a b => branch m lift (branch m lift l a) b
  | _ => branch m lift l r

theorem right_ok (hl : Models m lift l xs) (hr : Models m lift r ys) :
    Models m lift (right m lift l r) (xs ++ ys) := by
  cases hl with
  | fork a b => rw [List.append_assoc]; exact make m lift a (make m lift b hr)
  | empty => exact make m lift .empty hr
  | leaf x => exact make m lift (.leaf x) hr

theorem left_ok (hl : Models m lift l xs) (hr : Models m lift r ys) :
    Models m lift (left m lift l r) (xs ++ ys) := by
  cases hr with
  | fork a b => rw [← List.append_assoc]; exact make m lift (make m lift hl a) b
  | empty => exact make m lift hl .empty
  | leaf y => exact make m lift hl (.leaf y)

def rotate (l r : Tree A S) : Turn → Tree A S
  | .stay => branch m lift l r
  | .right => right m lift l r
  | .left => left m lift l r
  | .leftRight => match l with
    | .fork _ _ a b => right m lift (left m lift a b) r
    | _ => branch m lift l r
  | .rightLeft => match r with
    | .fork _ _ a b => left m lift l (right m lift a b)
    | _ => branch m lift l r

theorem rotations (hl : Models m lift l xs) (hr : Models m lift r ys) (turn : Turn) :
    Models m lift (rotate m lift l r turn) (xs ++ ys) := by
  cases turn with
  | stay => exact make m lift hl hr
  | left => exact left_ok m lift hl hr
  | right => exact right_ok m lift hl hr
  | leftRight =>
    cases hl with
    | fork a b => exact right_ok m lift (left_ok m lift a b) hr
    | empty => exact make m lift .empty hr
    | leaf x => exact make m lift (.leaf x) hr
  | rightLeft =>
    cases hr with
    | fork a b => exact left_ok m lift hl (right_ok m lift a b)
    | empty => exact make m lift hl .empty
    | leaf y => exact make m lift hl (.leaf y)

variable (pick : Tree A S → Tree A S → Turn)

def link (l r : Tree A S) :=
  match l,r with
  | .empty,_ => r
  | _,.empty => l
  | _,_ => rotate m lift l r (pick l r)

theorem link_ok (hl : Models m lift l xs) (hr : Models m lift r ys) :
    Models m lift (link m lift pick l r) (xs ++ ys) := by
  unfold link
  split
  · cases hl; exact hr
  · cases hr; simpa using hl
  · exact rotations m lift hl hr _

inductive Edit (A : Type) where
  | insert (v : A)
  | remove
  | replace (v : A)

def update (e : Edit A) : Nat → List A → List A
  | 0, [] => match e with
    | .insert v => [v]
    | _ => []
  | 0, x::xs => match e with
    | .insert v => v::x::xs
    | .remove => xs
    | .replace v => v::xs
  | _+1, [] => []
  | i+1, x::xs => x::update e i xs

theorem route (e : Edit A) (i : Nat) (xs ys : List A) :
    update e i (xs ++ ys) =
      if i < xs.length then update e i xs ++ ys
      else xs ++ update e (i-xs.length) ys := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => cases e <;> simp [update]
    | succ i => by_cases h : i < xs.length <;> simp [update,ih,h]

def edit (e : Edit A) : Nat → Tree A S → Tree A S
  | i, .empty => match i,e with
    | 0,.insert v => .leaf v
    | _,_ => .empty
  | i, .leaf x => match i,e with
    | 0,.insert v => branch m lift (.leaf v) (.leaf x)
    | 1,.insert v => branch m lift (.leaf x) (.leaf v)
    | 0,.replace v => .leaf v
    | 0,.remove => .empty
    | _,_ => .leaf x
  | i, .fork _ _ a b =>
    if i < size a then link m lift pick (edit e i a) b
    else link m lift pick a (edit e (i-size a) b)

theorem edit_ok (h : Models m lift t xs) (e : Edit A) (i : Nat) :
    Models m lift (edit m lift pick e i t) (update e i xs) := by
  induction h generalizing i with
  | empty =>
    cases i <;> cases e <;> first | exact .empty | exact .leaf _
  | leaf x =>
    cases i with
    | zero =>
      cases e with
      | insert v => exact make m lift (.leaf v) (.leaf x)
      | remove => exact .empty
      | replace v => exact .leaf v
    | succ i =>
      cases i <;> cases e <;> first | exact .leaf x | exact make m lift (.leaf x) (.leaf _)
  | fork hl hr il ir =>
    rw [edit,route,(cached m lift hl).1]
    split
    · exact link_ok m lift pick (il _) hr
    · exact link_ok m lift pick hl (ir _)

abbrev Change (A : Type) := Nat × Edit A

def run (t : Tree A S) (cs : List (Change A)) :=
  cs.foldl (fun tr c => edit m lift pick c.2 c.1 tr) t

def replay (xs : List A) (cs : List (Change A)) :=
  cs.foldl (fun rows c => update c.2 c.1 rows) xs

theorem history (h : Models m lift t xs) (cs : List (Change A)) :
    Models m lift (run m lift pick t cs) (replay xs cs) := by
  induction cs generalizing t xs with
  | nil => exact h
  | cons c cs ih => exact ih (edit_ok m lift pick h c.2 c.1)

theorem aggregate_eq (h : Models m lift t xs) (cs : List (Change A)) :
    total m lift (run m lift pick t cs) = full m lift (replay xs cs) :=
  (cached m lift (history m lift pick h cs)).2

theorem from_empty (cs : List (Change A)) :
    total m lift (run m lift pick .empty cs) = full m lift (replay [] cs) :=
  aggregate_eq m lift pick .empty cs

def optional (op : A → A → A) : Option A → Option A → Option A
  | none, y => y
  | some x, none => some x
  | some x, some y => some (op x y)

def extremum (op : A → A → A) (assoc : ∀ x y z, op (op x y) z = op x (op y z))
    (comm : ∀ x y, op x y = op y x) : Reduction (Option A) where
  op := optional op
  unit := none
  assoc := by intro x y z; cases x <;> cases y <;> cases z <;> simp [optional,assoc]
  left := by intros; rfl
  right := by intro x; cases x <;> rfl
  commutative := true
  comm := by intro _ x y; cases x <;> cases y <;> simp [optional,comm]

def minimum [LinearOrder A] : Reduction (Option A) := extremum min min_assoc min_comm
def maximum [LinearOrder A] : Reduction (Option A) := extremum max max_assoc max_comm

theorem concat_eq (turn : Tree String String → Tree String String → Turn)
    (cs : List (Change String)) :
    total concat id (run concat id turn .empty cs) = (replay [] cs).foldl (· ++ ·) "" := by
  simpa [full,concat] using from_empty concat id turn cs

/-- Midpoint construction. Fuel is only a structural recursion bound. -/
def build : Nat → List A → Tree A S
  | 0, _ => .empty
  | _+1, [] => .empty
  | _+1, [x] => .leaf x
  | k+1, x::y::rest =>
    let xs := x::y::rest
    branch m lift (build k (xs.take (xs.length / 2))) (build k (xs.drop (xs.length / 2)))

theorem build_ok (k : Nat) (xs : List A) (bound : xs.length ≤ k) :
    Models m lift (build m lift k xs) xs := by
  induction k generalizing xs with
  | zero =>
    have hx : xs = [] := by simpa using bound
    subst xs
    exact .empty
  | succ k ih =>
    match xs with
    | [] => exact .empty
    | [x] => exact .leaf x
    | x::y::rest =>
      let ys := x::y::rest
      have big : 2 ≤ ys.length := by simp [ys]
      have b : ys.length ≤ k + 1 := bound
      have l := ih (ys.take (ys.length / 2)) (by rw [List.length_take]; omega)
      have r := ih (ys.drop (ys.length / 2)) (by rw [List.length_drop]; omega)
      have result := make m lift l r
      rw [List.take_append_drop] at result
      exact result

theorem rebuilt_eq (xs : List A) (cs : List (Change A)) :
    total m lift (run m lift pick (build m lift xs.length xs) cs) =
      optimizedReduce m ((replay xs cs).map lift) := by
  rw [reduce_correct]
  exact aggregate_eq m lift pick (build_ok m lift xs.length xs le_rfl) cs

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Planner.Aggregation
