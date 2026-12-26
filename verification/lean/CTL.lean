import Modal
namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.TypedGraph.CTL
open scoped Classical
open Modal
noncomputable section
variable {A : Type} (m : Model A)

-- The five direct translations inherit the modal path theorems.

def step (all : Bool) (s : Finset A) :=
  if all then progress m s else diamond m s

def guarded (all : Bool) (p s : Finset A) := p ∩ step m all s
def untilSet (all : Bool) (p q : Finset A) := Mu.mu m.states (guarded m all p) false q

theorem mono (all : Bool) (p : Finset A) : Monotone (guarded m all p) := by
  intro a b h
  apply Finset.inter_subset_inter (Finset.Subset.refl _)
  cases all
  · exact (diaRule m).mono h
  · exact progressMono m h

/-- A finite witness for E, or a well-founded tree covering every branch for A. -/
inductive Until (all : Bool) (p q : Finset A) : A → Prop where
  | now {x} : x ∈ q → Until all p q x
  | some {x y} : all = false → x ∈ p → edge m x y → Until all p q y → Until all p q x
  | every {x} : all = true → x ∈ p → (∃ y, edge m x y) →
      (∀ y, edge m x y → Until all p q y) → Until all p q x

theorem untilSem (all : Bool) (p q : Finset A) (hq : q ⊆ m.states) (x : A) :
    x ∈ untilSet m all p q ↔ Until m all p q x := by
  have l := Mu.correct m.states (guarded m all p) false q (mono m all p) (by simp) hq
  constructor
  · let t := m.states.filter (Until m all p q)
    have sub : untilSet m all p q ⊆ t := by
      apply l.least
      intro v hv
      apply Finset.mem_filter.mpr
      rcases Finset.mem_union.mp hv with goal | next
      · exact ⟨hq goal,.now goal⟩
      obtain ⟨hu,h⟩ := Finset.mem_inter.mp next
      obtain ⟨hp,hs⟩ := Finset.mem_inter.mp h
      refine ⟨hu,?_⟩
      cases all with
      | false =>
        obtain ⟨y,hy,e⟩ := (existsSem m t v).mp hs
        exact .some rfl hp e (Finset.mem_filter.mp hy).2
      | true =>
        obtain ⟨hb,he⟩ := Finset.mem_filter.mp (show v ∈ progress m t from hs)
        exact .every rfl hp he (fun y e => (Finset.mem_filter.mp
          (((forallSem m t v).mp hb).2 y e)).2)
    exact fun h => (Finset.mem_filter.mp (sub h)).2
  · intro h
    unfold untilSet
    induction h with
    | now h => rw [← l.fixed]; exact Finset.mem_union_left _ h
    | some ha hp e _ ih =>
      subst all
      rw [← l.fixed]
      exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(m.valid _ _ e).1,
        Finset.mem_inter.mpr ⟨hp,(existsSem m _ _).mpr ⟨_,ih,e⟩⟩⟩)
    | every ha hp he _ ih =>
      subst all
      obtain ⟨y,e⟩ := he
      have hu := (m.valid _ _ e).1
      rw [← l.fixed]
      exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hu,
        Finset.mem_inter.mpr ⟨hp,show _ ∈ progress m _ from
          Finset.mem_filter.mpr ⟨(forallSem m _ _).mpr ⟨hu,ih⟩,y,e⟩⟩⟩)

def egBody (p s : Finset A) := p ∩ Nu.dual m.states (progress m) s
def eg (p : Finset A) := Nu.nu m.states (egBody m p)

theorem egMono (p : Finset A) : Monotone (egBody m p) :=
  fun _ _ h => Finset.inter_subset_inter (Finset.Subset.refl _)
    (Nu.dualMono _ _ (progressMono m) h)

-- Repeat the terminal state only to represent finite maximal paths as streams.
def pathStep (x y : A) := edge m x y ∨ (¬ ∃ z, edge m x z) ∧ y = x

theorem egStep (s : Finset A) (x : A) (hx : x ∈ m.states) :
    x ∈ Nu.dual m.states (progress m) s ↔
      (¬ ∃ z, edge m x z) ∨ ∃ y ∈ s, edge m x y := by
  simp only [Nu.dual,Finset.mem_sdiff,progress,Finset.mem_filter,forallSem]
  have valid : ∀ y, edge m x y → y ∈ m.states := fun y h => (m.valid y x h).2
  grind

theorem egSem (p : Finset A) (x : A) :
    x ∈ eg m p ↔ x ∈ m.states ∧ ∃ r : Nat → A, r 0 = x ∧
      ∀ i, r i ∈ p ∧ pathStep m (r i) (r (i+1)) := by
  have g := Nu.correct m.states (egBody m p) (egMono m p)
  constructor
  · intro hx
    let S := {v // v ∈ eg m p}
    have go : ∀ v : S, ∃ w : S, v.val ∈ p ∧ pathStep m v.val w.val := by
      intro v
      obtain ⟨hu,h⟩ := Finset.mem_inter.mp (g.fixed.ge v.property)
      obtain ⟨hp,hs⟩ := Finset.mem_inter.mp h
      rcases (egStep m (eg m p) v.val hu).mp hs with dead|⟨y,hy,e⟩
      · exact ⟨v,hp,.inr ⟨dead,rfl⟩⟩
      · exact ⟨⟨y,hy⟩,hp,.inl e⟩
    choose next hn using go
    let r : Nat → S := Nat.rec (motive := fun _ => S) ⟨x,hx⟩ (fun _ v => next v)
    exact ⟨g.bounded hx,fun i => (r i).val,rfl,fun i => hn (r i)⟩
  · rintro ⟨hx,r,rfl,h⟩
    let t := m.states.filter (fun v => ∃ i, r i = v)
    apply g.greatest t _ (Finset.mem_filter.mpr ⟨hx,0,rfl⟩)
    intro v hv
    obtain ⟨hu,i,rfl⟩ := Finset.mem_filter.mp hv
    refine Finset.mem_inter.mpr ⟨hu,Finset.mem_inter.mpr ⟨(h i).1,(egStep m t _ hu).mpr ?_⟩⟩
    rcases (h i).2 with e|dead
    · exact .inr ⟨_,Finset.mem_filter.mpr ⟨(m.valid _ _ e).2,i+1,rfl⟩,e⟩
    · exact .inl dead.1

inductive Unary where
  | neg | ex | ax | efOp | afOp | existsGlobal | always
inductive Binary where
  | con | dis | eu | au
inductive Formula (A : Type) where
  | atom (s : Finset A)
  | unary (op : Unary) (f : Formula A)
  | binary (op : Binary) (f g : Formula A)

def run1 (p : Finset A) : Unary → Finset A
  | .neg => m.states \ p
  | .ex => diamond m p
  | .ax => boxAll m p
  | .efOp => ef m p
  | .afOp => af m p
  | .existsGlobal => eg m p
  | .always => ag m p

def spec1 (p : Finset A) (x : A) : Unary → Prop
  | .neg => x ∉ p
  | .ex => ∃ y ∈ p, edge m x y
  | .ax => ∀ y, edge m x y → y ∈ p
  | .efOp => ∃ n, Path m (· ∈ p) n x
  | .afOp => Must m p x
  | .existsGlobal => ∃ r : Nat → A, r 0 = x ∧ ∀ i, r i ∈ p ∧ pathStep m (r i) (r (i+1))
  | .always => ∀ n, ¬Path m (· ∉ p) n x

def run2 (p q : Finset A) : Binary → Finset A
  | .con => p ∩ q
  | .dis => p ∪ q
  | .eu => untilSet m false p q
  | .au => untilSet m true p q

def spec2 (p q : Finset A) (x : A) : Binary → Prop
  | .con => x ∈ p ∧ x ∈ q
  | .dis => x ∈ p ∨ x ∈ q
  | .eu => Until m false p q x
  | .au => Until m true p q x

-- Inputs are validated by Rust. Restrict atoms to the universe in the model.
def eval : Formula A → Finset A
  | .atom p => m.states ∩ p
  | .unary op f => run1 m (eval f) op
  | .binary op f g => run2 m (eval f) (eval g) op

def spec : Formula A → Finset A
  | .atom p => m.states ∩ p
  | .unary op f => m.states.filter (fun x => spec1 m (spec f) x op)
  | .binary op f g => m.states.filter (fun x => spec2 m (spec f) (spec g) x op)

theorem bounded (f : Formula A) : spec m f ⊆ m.states := by
  cases f <;> simp only [spec] <;> first | exact Finset.inter_subset_left | exact Finset.filter_subset _ _

theorem untilBound (a : Bool) (p q : Finset A) (hq : q ⊆ m.states) :
    untilSet m a p q ⊆ m.states := by
  have l := Mu.correct m.states (guarded m a p) false q (mono m a p) (by simp) hq
  apply l.least
  exact Finset.union_subset hq Finset.inter_subset_left

theorem correct (f : Formula A) : eval m f = spec m f := by
  induction f with
  | atom p => rfl
  | unary op f ih =>
    rw [eval,spec,ih]
    have hp := bounded m f
    ext x
    rw [Finset.mem_filter]
    cases op with
    | neg => exact Finset.mem_sdiff
    | ex =>
      rw [run1,existsSem,spec1]
      exact ⟨fun ⟨y,h,e⟩ => ⟨(m.valid _ _ e).1,y,h,e⟩,And.right⟩
    | ax => exact forallSem m _ _
    | efOp => exact efSem m hp x
    | afOp =>
      rw [run1,spec1]
      refine ⟨fun h => ⟨?_,(afSem m hp x).mp h⟩,fun h => (afSem m hp x).mpr h.2⟩
      have l := Mu.correct m.states (progress m) false _ (progressMono m) (by simp) hp
      exact l.least _ (Finset.union_subset hp Finset.inter_subset_left) h
    | existsGlobal => exact egSem m _ _
    | always => exact agSem m _ _
  | binary op f g ih jh =>
    rw [eval,spec,ih,jh]
    have hp := bounded m f
    have hq := bounded m g
    ext x
    rw [Finset.mem_filter]
    cases op with
    | con => simp only [run2,spec2,Finset.mem_inter]; grind
    | dis => simp only [run2,spec2,Finset.mem_union]; grind
    | eu | au =>
      rw [run2,spec2,← untilSem m _ _ _ hq]
      exact ⟨fun h => ⟨untilBound m _ _ _ hq h,h⟩,And.right⟩

/-- Strong until on every maximal path, padding a finite path at its sink. -/
theorem allPaths (p q : Finset A) (x : A) :
    Until m true p q x ↔ ∀ r : Nat → A, r 0 = x →
      (∀ i, pathStep m (r i) (r (i+1))) →
      ∃ n, r n ∈ q ∧ ∀ i, i < n → r i ∈ p := by
  constructor
  · intro h
    induction h with
    | now h => intro r e _; exact ⟨0,e.symm ▸ h,by simp⟩
    | some ha => contradiction
    | every _ hp he _ ih =>
      rintro r rfl steps
      have e : edge m (r 0) (r 1) := (steps 0).resolve_right (fun d => d.1 he)
      obtain ⟨n,hq,hp'⟩ := ih _ e (fun i => r (i+1)) rfl (fun i => steps (i+1))
      refine ⟨n+1,hq,?_⟩
      intro i hi
      cases i with
      | zero => exact hp
      | succ i => exact hp' i (by omega)
  · intro paths
    by_contra bad
    let U := Until m true p q
    have go : ∀ v, ∃ w, pathStep m v w ∧ (¬ U v → v ∈ p → ¬ U w) := by
      intro v
      by_cases he : ∃ y, edge m v y
      · by_cases b : ¬ U v ∧ v ∈ p
        · have fail : ¬ ∀ y, edge m v y → U y := fun h => b.1 (.every rfl b.2 he h)
          push Not at fail
          obtain ⟨w,e,n⟩ := fail
          exact ⟨w,.inl e,fun _ _ => n⟩
        · obtain ⟨w,e⟩ := he
          exact ⟨w,.inl e,fun h k => False.elim (b ⟨h,k⟩)⟩
      · exact ⟨v,.inr ⟨he,rfl⟩,fun h _ => h⟩
    choose next h using go
    let r : Nat → A := Nat.rec (motive := fun _ => A) x (fun _ v => next v)
    obtain ⟨n,hq,hp⟩ := paths r rfl (fun i => (h (r i)).1)
    have inv : ∀ i, i ≤ n → ¬ U (r i) := by
      intro i
      induction i with
      | zero => exact fun _ => bad
      | succ i ih => intro hi; exact (h (r i)).2 (ih (by omega)) (hp i hi)
    exact inv n (by omega) (.now hq)

theorem somePath (p q : Finset A) (x : A) :
    Until m false p q x ↔ ∃ r : Nat → A, r 0 = x ∧
      ∃ n, r n ∈ q ∧ ∀ i, i < n → r i ∈ p ∧ edge m (r i) (r (i+1)) := by
  constructor
  · intro h
    induction h with
    | now h => exact ⟨fun _ => _,rfl,0,h,by simp⟩
    | every ha => contradiction
    | @some v w _ hp e _ ih =>
      obtain ⟨r,rfl,n,hq,hs⟩ := ih
      let s : Nat → A := fun i => Nat.casesOn (motive := fun _ => A) i v r
      refine ⟨s,rfl,n+1,hq,?_⟩
      intro i hi
      cases i with
      | zero => exact ⟨hp,e⟩
      | succ i => exact hs i (by omega)
  · rintro ⟨r,rfl,n,hq,hs⟩
    induction n generalizing r with
    | zero => exact .now hq
    | succ n ih =>
      obtain ⟨hp,e⟩ := hs 0 (by omega)
      exact .some rfl hp e (ih (fun i => r (i+1)) hq (fun i hi => hs (i+1) (by omega)))

theorem afUntil (q : Finset A) (x : A) :
    Must m q x ↔ Until m true m.states q x := by
  constructor
  · intro h
    induction h with
    | now h => exact .now h
    | later he _ ih =>
      obtain ⟨y,e⟩ := he
      exact .every rfl (m.valid _ _ e).1 ⟨y,e⟩ ih
  · intro h
    induction h with
    | now h => exact .now h
    | some ha => contradiction
    | every _ _ he _ ih => exact .later he ih

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.TypedGraph.CTL
