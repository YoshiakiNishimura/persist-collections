import TypedPlan

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Planner.FunctionLaws
open Classical
variable {A B C : Type}

structure Facts where
  unique : Bool
  ascending : Bool
  complete : Bool

variable [LinearOrder A] [LinearOrder B] [LinearOrder C]

structure Sound (p : Facts) (xs : List A) : Prop where
  unique : p.unique → xs.Nodup
  ascending : p.ascending → xs.Pairwise (· ≤ ·)
  complete : p.complete → ∀ x, x ∈ xs

/-- A false flag makes no claim. Evidence uses the same order as sorting. -/
structure Laws (f : A → B) where
  injective : Bool
  surjective : Bool
  monotone : Bool
  inj : injective → Function.Injective f
  surj : surjective → Function.Surjective f
  mono : monotone → Monotone f

variable {f : A → B} {g : B → C} {xs : List A} {p : Facts}

def compose (u : Laws f) (v : Laws g) : Laws (g ∘ f) where
  injective := u.injective && v.injective
  surjective := u.surjective && v.surjective
  monotone := u.monotone && v.monotone
  inj h := (v.inj (Bool.and_eq_true_iff.mp h).2).comp (u.inj (Bool.and_eq_true_iff.mp h).1)
  surj h := (v.surj (Bool.and_eq_true_iff.mp h).2).comp (u.surj (Bool.and_eq_true_iff.mp h).1)
  mono h := (v.mono (Bool.and_eq_true_iff.mp h).2).comp (u.mono (Bool.and_eq_true_iff.mp h).1)

def transfer (p : Facts) (u : Laws f) : Facts :=
  ⟨p.unique && u.injective,p.ascending && u.monotone,p.complete && u.surjective⟩

theorem map_sound (s : Sound p xs) (u : Laws f) :
    Sound (transfer p u) (xs.map f) := by
  constructor
  · intro h
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    exact (s.unique a).map (u.inj b)
  · intro h
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    exact (s.ascending a).map f (fun _ _ le => u.mono b le)
  · intro h y
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨x,hx⟩ := u.surj b y
    exact List.mem_map.mpr ⟨x,s.complete a x,hx⟩

theorem restrict_sound (s : Sound p xs) (pred : A → Bool) :
    Sound {p with complete := false} (xs.filter pred) :=
  ⟨fun h => (s.unique h).filter pred,fun h => (s.ascending h).filter pred,by simp⟩

def stableDistinct (xs : List A) := xs.reverse.dedup.reverse
def sorted (xs : List A) := xs.mergeSort (fun x y => decide (x ≤ y))

theorem skip_distinct (s : Sound p xs) :
    (if p.unique then xs else stableDistinct xs) = stableDistinct xs := by
  split
  · rename_i h
    have hr : xs.reverse.Nodup := by simpa using s.unique h
    simp [stableDistinct,hr.dedup]
  · rfl

theorem skip_sort (s : Sound p xs) :
    (if p.ascending then xs else sorted xs) = sorted xs := by
  split
  · rename_i h
    exact (List.mergeSort_of_pairwise (by simpa using s.ascending h)).symm
  · rfl

theorem skip_coverage (s : Sound p xs) :
    (if p.complete then True else ∀ x, x ∈ xs) ↔ ∀ x, x ∈ xs := by
  split
  · exact iff_of_true trivial (s.complete ‹_›)
  · rfl


theorem distinct_sound (s : Sound p xs) :
    Sound {p with unique := true} (stableDistinct xs) := by
  constructor
  · intro _
    simpa [stableDistinct] using List.nodup_dedup xs.reverse
  · intro h
    have sub : (stableDistinct xs).Sublist xs := by
      simpa [stableDistinct] using (List.dedup_sublist xs.reverse).reverse
    exact (s.ascending h).sublist sub
  · intro h x
    simpa [stableDistinct] using s.complete h x

theorem sort_sound (s : Sound p xs) :
    Sound {p with ascending := true} (sorted xs) := by
  have perm : (sorted xs).Perm xs := List.mergeSort_perm _ _
  constructor
  · exact fun h => perm.symm.nodup (s.unique h)
  · intro _
    have h := List.pairwise_mergeSort (le := fun a b : A => decide (a ≤ b))
      (by simp; exact fun _ _ _ => le_trans) (by simp; exact le_total) xs
    simpa [sorted] using h
  · exact fun h x => perm.mem_iff.mpr (s.complete h x)

-- Algebraic reductions do not require an order on the accumulator.
structure Reduction (T : Type) where
  op : T → T → T
  unit : T
  assoc : ∀ a b c, op (op a b) c = op a (op b c)
  left : ∀ a, op unit a = a
  right : ∀ a, op a unit = a
  commutative : Bool
  comm : commutative → ∀ a b, op a b = op b a

variable {T : Type} (m : Reduction T)

theorem fold_acc (xs : List T) (a : T) :
    xs.foldl m.op a = m.op a (xs.foldl m.op m.unit) := by
  induction xs generalizing a with
  | nil => simp [m.right]
  | cons x xs ih =>
    simp only [List.foldl_cons,m.left]
    rw [ih (m.op a x), ih x, m.assoc]

theorem blocks (xs ys : List T) :
    m.op (xs.foldl m.op m.unit) (ys.foldl m.op m.unit) =
      (xs ++ ys).foldl m.op m.unit := by
  rw [List.foldl_append]
  exact (fold_acc m ys _).symm

def lanes : List T → T → T → T
  | [],a,b => m.op a b
  | x::xs,a,b => lanes xs b (m.op a x)

theorem lanes_ok (h : m.commutative) (xs : List T) (a b : T) :
    lanes m xs a b = xs.foldl m.op (m.op a b) := by
  induction xs generalizing a b with
  | nil => rfl
  | cons x xs ih => rw [lanes,ih,← m.assoc,m.comm h b a,List.foldl_cons]

def optimizedReduce (xs : List T) :=
  if xs.length < 2 then xs.foldl m.op m.unit
  else if m.commutative then lanes m xs m.unit m.unit
  else m.op ((xs.take (xs.length / 2)).foldl m.op m.unit)
            ((xs.drop (xs.length / 2)).foldl m.op m.unit)

theorem reduce_correct (xs : List T) :
    optimizedReduce m xs = xs.foldl m.op m.unit := by
  unfold optimizedReduce
  split
  · rfl
  split
  · rename_i h
    rw [lanes_ok m h,m.left]
  · rw [blocks,List.take_append_drop]

def wrappingSum : Reduction UInt64 where
  op := (· + ·)
  unit := 0
  assoc := UInt64.add_assoc
  left := by simp
  right := by simp
  commutative := true
  comm _ := UInt64.add_comm

def concat : Reduction String where
  op := (· ++ ·)
  unit := ""
  assoc := by intros; exact String.append_assoc
  left := by simp
  right := by simp
  commutative := false
  comm := by simp

/-- A certified suffix of a typed plan. The source facts are evidence
    about the actual output, not unverified claims from a caller. -/
structure Certified (X : Type) [LinearOrder X] where
  facts : Facts
  original : List X
  optimized : List X
  valid : Sound facts original
  same : optimized = original

noncomputable def start (q : Typed.Plan A) (s : Sound p (Typed.eval q)) : Certified A :=
  ⟨p,Typed.eval q,Typed.consume q Typed.emit [],s,Typed.optimized_eq q⟩

def Certified.map (q : Certified A) (u : Laws f) : Certified B :=
  ⟨transfer q.facts u,q.original.map f,q.optimized.map f,map_sound q.valid u,
    by rw [q.same]⟩

def Certified.restrict (q : Certified A) (pred : A → Bool) : Certified A :=
  ⟨{q.facts with complete := false},q.original.filter pred,q.optimized.filter pred,
    restrict_sound q.valid pred,by rw [q.same]⟩

def Certified.distinct (q : Certified A) : Certified A :=
  ⟨{q.facts with unique := true},stableDistinct q.original,
    if q.facts.unique then q.optimized else stableDistinct q.optimized,
    distinct_sound q.valid,by rw [q.same]; exact skip_distinct q.valid⟩

def Certified.sort (q : Certified A) : Certified A :=
  ⟨{q.facts with ascending := true},sorted q.original,
    if q.facts.ascending then q.optimized else sorted q.optimized,
    sort_sound q.valid,by rw [q.same]; exact skip_sort q.valid⟩

theorem coverage_correct (q : Certified A) :
    (if q.facts.complete then True else ∀ x, x ∈ q.optimized) ↔ ∀ x, x ∈ q.original := by
  rw [q.same]
  exact skip_coverage q.valid

theorem plan_reduce_correct (q : Certified A) (op : Reduction A) :
    optimizedReduce op q.optimized = q.original.foldl op.op op.unit := by
  rw [q.same,reduce_correct]


/-- Exhaustive finite certification. The frozen lookup table is read in
    strictly increasing input order. No purity assumption about its builder
    is needed once the output function f is fixed. -/
def checked (f : A → B) (input : List A) (output : Finset B)
    (full : ∀ a, a ∈ input) (asc : input.Pairwise (· < ·)) (allB : ∀ b, b ∈ output)
    (i s m : Bool)
    (hi : i → (input.toFinset.image f).card = input.toFinset.card)
    (hs : s → (input.toFinset.image f).card = output.card)
    (hm : m → (input.map f).Pairwise (· ≤ ·)) : Laws f where
  injective := i
  surjective := s
  monotone := m
  inj h := by
    intro a b eq
    exact (Finset.card_image_iff.mp (hi h)) (List.mem_toFinset.mpr (full a))
      (List.mem_toFinset.mpr (full b)) eq
  surj h := by
    have eq := Finset.eq_of_subset_of_card_le
      (show input.toFinset.image f ⊆ output from fun x _ => allB x) (hs h).ge
    intro b
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp (eq.symm ▸ allB b : b ∈ input.toFinset.image f)
    exact ⟨x,hx⟩
  mono h := by
    intro a b le
    obtain ⟨u,rfl⟩ := List.get_of_mem (full a)
    obtain ⟨v,rfl⟩ := List.get_of_mem (full b)
    rcases lt_trichotomy u v with lt|eq|gt
    · exact List.pairwise_iff_get.mp (List.pairwise_map.mp (hm h)) u v lt
    · exact eq ▸ le_rfl
    · exact False.elim ((List.pairwise_iff_get.mp asc v u gt).not_ge le)

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Planner.FunctionLaws
