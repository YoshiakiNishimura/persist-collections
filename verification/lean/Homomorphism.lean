import FunctionLaws

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Planner.Hom
open FunctionLaws

variable {A B C : Type} {m : Reduction A} {n : Reduction B} {p : Reduction C}

/-- Both operations are part of the type. Preservation of the unit is
    independent of preservation of a binary combination. -/
structure Homomorphism (m : Reduction A) (n : Reduction B) where
  apply : A → B
  unit : apply m.unit = n.unit
  combine : ∀ x y, apply (m.op x y) = n.op (apply x) (apply y)

def compose (f : Homomorphism m n) (g : Homomorphism n p) : Homomorphism m p where
  apply := g.apply ∘ f.apply
  unit := by simp [f.unit,g.unit]
  combine := by intros; simp [f.combine,g.combine]

def scale (k : UInt64) : Homomorphism wrappingSum wrappingSum where
  apply x := x * k
  unit := by simp [wrappingSum]
  combine _ _ := UInt64.add_mul

def utf8Bytes : Homomorphism concat wrappingSum where
  apply x := UInt64.ofNat x.utf8ByteSize
  unit := rfl
  combine x y := by
    change UInt64.ofNat (x ++ y).utf8ByteSize = _
    rw [String.utf8ByteSize_append,UInt64.ofNat_add]
    rfl

variable (h : Homomorphism m n)

theorem accumulator (xs : List A) (init : A) :
    h.apply (xs.foldl m.op init) = (xs.map h.apply).foldl n.op (h.apply init) := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons,ih,h.combine,List.map_cons,List.foldl_cons]

theorem interchange (xs : List A) :
    h.apply (xs.foldl m.op m.unit) = (xs.map h.apply).foldl n.op n.unit := by
  rw [accumulator,h.unit]

inductive Order where
  | mapFirst
  | foldFirst

def choose (requested : Order) (mapWork foldWork : Nat) :=
  if mapWork < foldWork then Order.mapFirst
  else if foldWork < mapWork then Order.foldFirst else requested

def reference (xs : List A) : Order → B
  | .mapFirst => (xs.map h.apply).foldl n.op n.unit
  | .foldFirst => h.apply (xs.foldl m.op m.unit)

def optimized (xs : List A) : Order → B
  | .mapFirst => optimizedReduce n (xs.map h.apply)
  | .foldFirst => h.apply (optimizedReduce m xs)

theorem any_schedule (xs : List A) (chosen requested : Order) :
    optimized h xs chosen = reference h xs requested := by
  cases chosen <;> cases requested <;> simp [optimized,reference,reduce_correct,interchange]

/-- No freshness or accuracy hypothesis about costs. Source execution is
    the fused typed interpreter and either reduction may use its own laws. -/
theorem optimized_eq (q : Typed.Plan A) (requested : Order) (mapWork foldWork : Nat) :
    optimized h (Typed.consume q Typed.emit []) (choose requested mapWork foldWork) =
      reference h (Typed.eval q) requested := by
  rw [Typed.optimized_eq,any_schedule h _ _ requested]

def wrappingProduct : Reduction UInt64 where
  op := (· * ·)
  unit := 1
  assoc := UInt64.mul_assoc
  left := by simp
  right := by simp
  commutative := true
  comm := by simp; exact fun _ _ => UInt64.mul_comm _ _

/-- A witness for addition would be unsound for the product of the same type. -/
theorem scale_two_not_product :
    ¬ ∃ h : Homomorphism wrappingProduct wrappingProduct, h.apply = (scale 2).apply := by
  rintro ⟨h,eq⟩
  have one := h.unit
  rw [eq] at one
  exact absurd one (by decide)

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Planner.Hom
