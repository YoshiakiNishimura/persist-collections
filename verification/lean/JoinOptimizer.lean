import JoinStrategy

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Planner.JoinPlanning
open Aeneas Aeneas.Std Result
open joining (JoinStrategy)

abbrev Candidates := JoinStrategy → Std.U64 → Prop

def best (p : Candidates) (b : JoinStrategy × Std.U64) :=
  p b.1 b.2 ∧ ∀ s w, p s w → b.2.val ≤ w.val

def addPath (p : Candidates) (s : JoinStrategy) (c : Option Std.U64) : Candidates :=
  fun t w => p t w ∨ (t = s ∧ c = some w)

theorem improve_best {p : Candidates} {b : JoinStrategy × Std.U64}
    (hb : best p b) (s : JoinStrategy) (c : Option Std.U64) :
    ∃ a, joining.improve b s c = ok a ∧ best (addPath p s c) a := by
  cases c with
  | none =>
    exact ⟨b,rfl,by simpa [best,addPath] using hb⟩
  | some w =>
    unfold joining.improve
    simp only [uncurry]
    split
    · rename_i h
      have lt : w.val < b.2.val := h
      refine ⟨_,rfl,Or.inr ⟨rfl,rfl⟩,?_⟩
      intro t v hv
      rcases hv with old|⟨_,eq⟩
      · exact Nat.le_trans lt.le (hb.2 t v old)
      · exact Nat.le_of_eq (congrArg (fun z : Std.U64 => z.val) (Option.some.inj eq))
    · rename_i h
      have le : b.2.val ≤ w.val := Nat.le_of_not_lt h
      refine ⟨_,rfl,Or.inl hb.1,?_⟩
      intro t v hv
      rcases hv with old|⟨_,eq⟩
      · exact hb.2 t v old
      · exact Option.some.inj eq ▸ le

def paths (n : Std.U64) (m i h : Option Std.U64) :=
  addPath (addPath (addPath (fun s w => s = .NestedLoop ∧ n = w)
    .Merge m) .Index i) .Hash h

theorem minimum (n : Std.U64) (m i h : Option Std.U64) :
    ∃ b, joining.cheapest n m i h = ok b.1 ∧ best (paths n m i h) b := by
  have start : best (fun s w => s = .NestedLoop ∧ n = w) (.NestedLoop,n) := by
    simp [best]
  obtain ⟨a,ha,ba⟩ := improve_best start .Merge m
  obtain ⟨b,hb,bb⟩ := improve_best ba .Index i
  obtain ⟨c,hc,bc⟩ := improve_best bb .Hash h
  refine ⟨c,?_,bc⟩
  simp [joining.cheapest,ha,hb,hc,uncurry]

/-- Statistics can influence all four work estimates but cannot enable a path. -/
structure Scores where
  nested : Std.U64
  merge : Std.U64
  index : Std.U64
  hash : Std.U64

def optimize (h o i : Bool) (w : Scores) :=
  joining.cheapest w.nested (if o then some w.merge else none)
    (if i then some w.index else none) (if h then some w.hash else none)

theorem eligible (h o i : Bool) (w : Scores) :
    ∃ s, optimize h o i w = ok s ∧ joining.choose s true h o i = ok (some s) := by
  unfold optimize
  obtain ⟨b,hb,mem,_⟩ := minimum w.nested (if o then some w.merge else none)
    (if i then some w.index else none) (if h then some w.hash else none)
  refine ⟨b.1,hb,?_⟩
  rw [selection]
  rcases mem with ((⟨a,_⟩|⟨a,c⟩)|⟨a,c⟩)|⟨a,c⟩
  · rw [a]; rfl
  · cases o <;> simp_all [policy]
  · cases i <;> simp_all [policy]
  · cases h <;> simp_all [policy]

variable {K L R : Type} [LinearOrder K]
  (l : L → K) (r : R → K) (xs : List L) (ys : List R) (hash : K → Nat)
  (h o i : Bool) (order : o → sorted l xs ∧ sorted r ys)

def runJoin (w : Scores) : Result (List (L × R)) := do
  let s ← optimize h o i w
  ok (execute l r xs ys (fun x y => decide (l x = r y)) hash s)

include order in
theorem correct (w : Scores) :
    runJoin l r xs ys hash h o i w =
      ok (Joining.pairs xs ys (fun x y => decide (l x = r y))) := by
  obtain ⟨s,hs,gate⟩ := eligible h o i w
  unfold runJoin
  simp only [hs,bind_ok]
  exact congrArg Result.ok (equivalent l r xs ys _ hash gate (fun _ => rfl) order)

include order in
theorem stale_statistics (old fresh : Scores) :
    runJoin l r xs ys hash h o i old = runJoin l r xs ys hash h o i fresh := by
  rw [correct l r xs ys hash h o i order, correct l r xs ys hash h o i order]

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Planner.JoinPlanning
