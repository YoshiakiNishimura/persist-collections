import LogicalPlan

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Planner.Typed
open Classical

variable {A B K S : Type}

/-- Equality keys need only decidable equality. Ordered keys additionally
    carry evidence for the physical optimizer. -/
inductive Key (K : Type) where
  | equality (eq : DecidableEq K)
  | ordered (ord : LinearOrder K) (hash : Option (K → Nat)) (scores : JoinPlanning.Scores)

def reference (k : Key K) (l : A → K) (r : B → K) (xs : List A) (ys : List B) :=
  match k with
  | .equality eq =>
    letI := eq
    Joining.pairs xs ys fun x y => decide (l x = r y)
  | .ordered ord _ _ =>
    letI := ord
    Joining.pairs xs ys fun x y => decide (l x = r y)

def sortedInputs [LinearOrder K] (l : A → K) (r : B → K) (xs : List A) (ys : List B) :=
  JoinPlanning.sorted l xs ∧ JoinPlanning.sorted r ys

noncomputable def physical (k : Key K) (l : A → K) (r : B → K) (xs : List A) (ys : List B) :=
  match k with
  | .equality _ => reference k l r xs ys
  | .ordered ord hash costs =>
    letI := ord
    let s := (JoinPlanning.eligible hash.isSome (decide (sortedInputs l r xs ys)) false costs).choose
    JoinPlanning.execute l r xs ys (fun x y => decide (l x = r y)) (hash.getD (fun _ => 0)) s

theorem physical_correct (k : Key K) (l : A → K) (r : B → K) (xs : List A) (ys : List B) :
    physical k l r xs ys = reference k l r xs ys := by
  cases k with
  | equality => rfl
  | ordered ord hash costs =>
    let := ord
    have gate := (JoinPlanning.eligible hash.isSome (decide (sortedInputs l r xs ys)) false costs).choose_spec.2
    exact JoinPlanning.equivalent l r xs ys _ _ gate (fun _ => rfl)
      (fun h => of_decide_eq_true (p := sortedInputs l r xs ys) h)

def groups [LinearOrder K] (key : A → K) (xs : List A) : List (K × List A) :=
  ((xs.map key).dedup.mergeSort (fun a b => decide (a ≤ b))).map fun k =>
    (k, xs.filter fun x => decide (key x = k))

inductive Plan : Type → Type 1 where
  | source {A : Type} (xs : List A) : Plan A
  | restrict {A : Type} (q : Plan A) (p : A → Bool) : Plan A
  | map {A B : Type} (q : Plan A) (f : A → B) : Plan B
  | join {A B K : Type} (x : Plan A) (y : Plan B) (k : Key K)
      (l : A → K) (r : B → K) : Plan (A × B)
  | groupBy {A K : Type} (q : Plan A) (ord : LinearOrder K) (key : A → K) : Plan (K × List A)
  | fold {A S : Type} (q : Plan A) (s : S) (step : S → A → S) : Plan S

def eval : {A : Type} → Plan A → List A
  | _, .source xs => xs
  | _, .restrict q p => (eval q).filter p
  | _, .map q f => (eval q).map f
  | _, .join x y k l r => reference k l r (eval x) (eval y)
  | _, .groupBy q ord key => @groups _ _ ord key (eval q)
  | _, .fold q s step => [(eval q).foldl step s]

def emit (xs : List A) (x : A) := xs ++ [x]

theorem materialize (xs : List A) (acc : List A) : xs.foldl emit acc = acc ++ xs := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons,ih]; simp [emit]

/-- Push the consumer through unary stages. A join or group materializes
    its child inputs. Fold uses its own accumulator and emits one result. -/
noncomputable def consume : {A : Type} → Plan A → {S : Type} → (S → A → S) → S → S
  | _, .source xs, _, f, s => xs.foldl f s
  | _, .restrict q p, _, f, s => consume q (fun a x => if p x then f a x else a) s
  | _, .map q g, _, f, s => consume q (fun a x => f a (g x)) s
  | _, .join x y k l r, _, f, s =>
    (physical k l r (consume x emit []) (consume y emit [])).foldl f s
  | _, .groupBy q ord key, _, f, s => (@groups _ _ ord key (consume q emit [])).foldl f s
  | _, .fold q init step, _, f, s => f s (consume q step init)

theorem fusion (q : Plan A) (f : S → A → S) (s : S) :
    consume q f s = (eval q).foldl f s := by
  induction q generalizing S <;>
    simp_all [consume,eval,List.foldl_filter,List.foldl_map,physical_correct,materialize]

theorem optimized_eq (q : Plan A) : consume q emit [] = eval q := by
  rw [fusion,materialize,List.nil_append]

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Planner.Typed
