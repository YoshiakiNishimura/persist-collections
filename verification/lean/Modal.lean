import GreatestFixedPoint

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.TypedGraph.Modal
open scoped Classical
noncomputable section
variable {A B : Type}
structure Model (A : Type) where
  states : Finset A
  pred : A → Finset A
  valid : ∀ y x, x ∈ pred y → x ∈ states ∧ y ∈ states

variable (m : Model A)
def edge (x y : A) := x ∈ m.pred y
def diamond := Mu.expand m.pred
def boxAll := Nu.dual m.states (diamond m)

theorem existsSem (p : Finset A) (x : A) :
    x ∈ diamond m p ↔ ∃ y ∈ p, edge m x y := Finset.mem_biUnion

theorem forallSem (p : Finset A) (x : A) :
    x ∈ boxAll m p ↔ x ∈ m.states ∧ ∀ y, edge m x y → y ∈ p := by
  simp only [boxAll,Nu.dual,Finset.mem_sdiff,existsSem]
  have ok : ∀ y, edge m x y → y ∈ m.states := fun y h => (m.valid y x h).2
  grind

def diaRule : Mu.Rule A A := Mu.row m.pred
def boxRule : Mu.Rule A A := Nu.dualRule m.states (diaRule m)

def conjunction (p q : Mu.Rule A B) : Mu.Rule A B :=
  ⟨fun s => p.run s ∩ q.run s,false,
    fun _ _ h => Finset.inter_subset_inter (p.mono h) (q.mono h),by simp⟩

/-- Path with exactly n edges, including the zero-length case. -/
def Path (p : A → Prop) : Nat → A → Prop
  | 0, x => p x
  | n+1, x => ∃ y, edge m x y ∧ Path p n y

def ef (p : Finset A) := Mu.mu m.states (diamond m) false p
theorem efSem {p : Finset A} (inside : p ⊆ m.states) (x : A) :
    x ∈ ef m p ↔ x ∈ m.states ∧ ∃ n, Path m (· ∈ p) n x := by
  have l := Mu.correct m.states (diamond m) false p (diaRule m).mono (by simp) inside
  constructor
  · let target := m.states.filter (fun v => ∃ n, Path m (· ∈ p) n v)
    have sub : ef m p ⊆ target := by
      apply l.least
      intro v hv
      apply Finset.mem_filter.mpr
      rcases Finset.mem_union.mp hv with hp | hs
      · exact ⟨inside hp,0,hp⟩
      obtain ⟨hu,h⟩ := Finset.mem_inter.mp hs
      obtain ⟨w,hw,e⟩ := (existsSem m target v).mp h
      obtain ⟨n,path⟩ := (Finset.mem_filter.mp hw).2
      exact ⟨hu,n+1,w,e,path⟩
    exact fun h => Finset.mem_filter.mp (sub h)
  · rintro ⟨hx,n,path⟩
    unfold ef
    induction n generalizing x with
    | zero => rw [← l.fixed]; exact Finset.mem_union_left _ path
    | succ n ih =>
      obtain ⟨y,e,h⟩ := path
      rw [← l.fixed]
      exact Finset.mem_union_right _ (Finset.mem_inter.mpr
        ⟨hx,(existsSem m _ _).mpr ⟨y,ih y (m.valid y x e).2 h,e⟩⟩)

theorem safeMono (q : A → Prop) : Monotone (Nu.safeBody m.states q m.pred) := by
  intro a b h
  unfold Nu.safeBody
  exact Finset.filter_subset_filter _ ((boxRule m).mono h)

def ag (p : Finset A) := Nu.nu m.states (Nu.safeBody m.states (· ∈ p) m.pred)

theorem agSem (p : Finset A) (x : A) :
    x ∈ ag m p ↔ x ∈ m.states ∧ ∀ n, ¬Path m (· ∉ p) n x := by
  have s := Nu.largestSafe m.states (· ∈ p) m.pred
  constructor
  · intro hx
    have mono : Monotone (Nu.safeBody m.states (· ∈ p) m.pred) :=
      safeMono m _
    refine ⟨(Nu.correct _ _ mono).bounded hx,?_⟩
    intro n
    induction n generalizing x with
    | zero => exact fun h => h (s.1 x hx).1
    | succ n ih =>
      rintro ⟨y,e,path⟩
      exact ih y ((s.1 x hx).2 y (m.valid y x e).2 e) path
  · rintro ⟨hx,no⟩
    let t := m.states.filter (fun v => ∀ n, ¬Path m (· ∉ p) n v)
    apply s.2 t (Finset.filter_subset _ _) _ (Finset.mem_filter.mpr ⟨hx,no⟩)
    intro v hv
    have ok := (Finset.mem_filter.mp hv).2
    exact ⟨Classical.byContradiction (fun h => ok 0 h),fun y hy e =>
      Finset.mem_filter.mpr ⟨hy,fun n h => ok (n+1) ⟨y,e,h⟩⟩⟩

def progress (s : Finset A) := (boxAll m s).filter (fun x => ∃ y, edge m x y)
def af (p : Finset A) := Mu.mu m.states (progress m) false p

/-- Strong eventuality on maximal paths. No progress at an unlabelled
    sink, even though the raw box holds there. -/
inductive Must (p : Finset A) : A → Prop where
  | now {x} : x ∈ p → Must p x
  | later {x} : (∃ y, edge m x y) → (∀ y, edge m x y → Must p y) → Must p x

theorem progressMono : Monotone (progress m) :=
  fun _ _ sub => Finset.filter_subset_filter _ ((boxRule m).mono sub)

theorem afSem {p : Finset A} (inside : p ⊆ m.states) (x : A) :
    x ∈ af m p ↔ Must m p x := by
  have l := Mu.correct m.states (progress m) false p (progressMono m) (by simp) inside
  constructor
  · let t := m.states.filter (Must m p)
    have sub : af m p ⊆ t := by
      apply l.least
      intro v hv
      apply Finset.mem_filter.mpr
      rcases Finset.mem_union.mp hv with hp|hs
      · exact ⟨inside hp,.now hp⟩
      obtain ⟨hu,h⟩ := Finset.mem_inter.mp hs
      obtain ⟨b,e⟩ := Finset.mem_filter.mp h
      exact ⟨hu,.later e (fun y r => (Finset.mem_filter.mp
        (((forallSem m t v).mp b).2 y r)).2)⟩
    exact fun h => (Finset.mem_filter.mp (sub h)).2
  · intro h
    unfold af
    induction h with
    | now h => rw [← l.fixed]; exact Finset.mem_union_left _ h
    | @later x e _ ih =>
      obtain ⟨y,r⟩ := e
      have hx := (m.valid y x r).1
      rw [← l.fixed]
      exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx,
        Finset.mem_filter.mpr ⟨(forallSem m _ _).mpr ⟨hx,ih⟩,y,r⟩⟩)

def checkpoint (p z : Finset A) := m.states ∩ (diamond m z).filter (· ∈ p)
def rounds (p z : Finset A) := ef m (checkpoint m p z)
def fair (p : Finset A) := Nu.nu m.states (rounds m p)

theorem roundsMono (p : Finset A) : Monotone (rounds m p) := by
  intro a b h
  apply Nu.muSeed m.states (diamond m) _ Finset.inter_subset_left (diaRule m).mono
  exact Finset.inter_subset_inter (Finset.Subset.refl _)
    (Finset.filter_subset_filter _ ((diaRule m).mono h))

/-- Each finite block ends by leaving an accepting state, so consumes ≥1 edge. -/
def Block (p : Finset A) (x y : A) :=
  ∃ n, Path m (fun v => v ∈ p ∧ edge m v y) n x

theorem splitPath (p z : Finset A) (n : Nat) (x : A) :
    Path m (· ∈ checkpoint m p z) n x ↔
      ∃ y ∈ z, Path m (fun v => v ∈ p ∧ edge m v y) n x := by
  induction n generalizing x with
  | zero =>
    have valid : ∀ y, edge m x y → x ∈ m.states := fun y h => (m.valid y x h).1
    simp only [Path,checkpoint,Finset.mem_inter,Finset.mem_filter,existsSem]
    grind
  | succ n ih => simp only [Path,ih]; grind

theorem roundSem (p z : Finset A) (x : A) :
    x ∈ rounds m p z ↔ x ∈ m.states ∧ ∃ y ∈ z, Block m p x y := by
  unfold rounds
  rw [efSem m (p := checkpoint m p z) Finset.inter_subset_left]
  simp only [splitPath,Block]
  grind

theorem source {p : Finset A} {x y : A} (b : Block m p x y) : x ∈ m.states := by
  obtain ⟨n,h⟩ := b
  cases n with
  | zero => exact (m.valid y x h.2).1
  | succ n => obtain ⟨v,e,_⟩ := h; exact (m.valid v x e).1

theorem fairSem (p : Finset A) (x : A) :
    x ∈ fair m p ↔ ∃ run : Nat → A, run 0 = x ∧ ∀ i, Block m p (run i) (run (i+1)) := by
  have g := Nu.correct m.states (rounds m p) (roundsMono m p)
  constructor
  · intro hx
    let S := {v // v ∈ fair m p}
    have step : ∀ v : S, ∃ w : S, Block m p v.val w.val := by
      intro v
      obtain ⟨_,y,hy,b⟩ := (roundSem m p (fair m p) v.val).mp
        (Finset.mem_inter.mp (g.fixed.ge v.property)).2
      exact ⟨⟨y,hy⟩,b⟩
    choose next hn using step
    let walk : Nat → S := Nat.rec (motive := fun _ => S) ⟨x,hx⟩ (fun _ v => next v)
    exact ⟨fun n => (walk n).val,rfl,fun n => hn (walk n)⟩
  · rintro ⟨run,rfl,h⟩
    let s := m.states.filter (fun v => ∃ n, run n = v)
    have mem : ∀ n, run n ∈ s := fun n => Finset.mem_filter.mpr ⟨source m (h n),n,rfl⟩
    apply g.greatest s _ (mem 0)
    intro v hv
    obtain ⟨hu,i,rfl⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_inter.mpr ⟨hu,(roundSem m p s _).mpr ⟨hu,_,mem (i+1),h i⟩⟩

theorem efOptimized {p : Finset A} (inside : p ⊆ m.states) :
    ef m p = Mu.mu m.states (diamond m) true p :=
  Mu.same _ _ _ (Mu.expandAdd m.pred) inside

theorem agOptimized (p : Finset A) :
    ag m p = m.states \ Mu.mu m.states
      (Nu.dual m.states (Nu.safeBody m.states (· ∈ p) m.pred)) false ∅ := by
  apply Nu.duality
  exact safeMono m _

theorem fairOptimized (p : Finset A) :
    fair m p = m.states \ Mu.mu m.states (Nu.dual m.states (rounds m p)) false ∅ :=
  Nu.duality _ _ (roundsMono m p)

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.TypedGraph.Modal
