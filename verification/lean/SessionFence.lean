import SessionPayload

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.PointGet

variable {α K : Type} [DecidableEq K] {p b : Nat}
variable {c : Payload α p b} {d : Snapshot α}

-- Keys project either leaf rows or child links. Empty pages have no fence.
def validate (keys : α → List K) (first : K) (value : Option (α × Nat)) :=
  value.filter fun pair => (keys pair.1).head? == some first

theorem validIff (keys : α → List K) (first : K) (value : Option (α × Nat)) (v : α × Nat) :
    validate keys first value = some v ↔
      value = some v ∧ ∃ tail, keys v.1 = first :: tail := by
  cases value with
  | none => simp [validate]
  | some w =>
    by_cases e : w = v
    · subst w
      cases eq : keys v.1 <;> simp [validate,Option.filter,eq]
    · simp [validate,Option.filter,e]

structure Checked (K : Type) where
  request : Request
  first : K

-- fetch is pure. Only commit its proposed FIFO update on successful validation.
def checked (keys : α → List K) (d : Snapshot α) (c : Payload α p b) (r : Checked K) :=
  let step := fetch d c r.request
  match validate keys r.first step.1 with
  | none => (none,c)
  | some v => (some v,step.2)

theorem checkedSpec (keys : α → List K) (h : c.Sound d) (r : Checked K) :
    (checked keys d c r).1 =
      validate keys r.first (d.read r.request.address r.request.count) ∧
    (checked keys d c r).2.Sound d ∧
    ((checked keys d c r).1 = none → (checked keys d c r).2 = c) := by
  obtain ⟨same,sound⟩ := fetchSpec h r.request
  unfold checked
  dsimp only
  rw [same]
  split
  next e => exact ⟨e.symm,h,fun _ => rfl⟩
  next v e => exact ⟨e.symm,sound,by simp⟩

theorem wrongFence (keys : α → List K) (d : Snapshot α) (r : Checked K)
    (hit : c.entries r.request.address = some v)
    (bad : (keys v.1).head? ≠ some r.first) : checked keys d c r = (none,c) := by
  simp [checked,fetch,hit,validate,Option.filter,bad]

def checkedTrace (keys : α → List K) (d : Snapshot α) (c : Payload α p b) :
    List (Checked K) → List (Option (α × Nat)) × Payload α p b
  | [] => ([],c)
  | r::rs =>
    let step := checked keys d c r
    let rest := checkedTrace keys d step.2 rs
    (step.1 :: rest.1,rest.2)

theorem checkedTraceSpec (keys : α → List K) (h : c.Sound d) (rs : List (Checked K)) :
    (checkedTrace keys d c rs).1 = rs.map (fun r =>
      validate keys r.first (d.read r.request.address r.request.count)) ∧
    (checkedTrace keys d c rs).2.Sound d := by
  induction rs generalizing c with
  | nil => exact ⟨rfl,h⟩
  | cons r rs ih =>
    obtain ⟨eq,valid,_⟩ := checkedSpec keys h r
    obtain ⟨tail,final⟩ := ih valid
    exact ⟨by simp only [checkedTrace,eq,tail,List.map_cons],final⟩

theorem acceptedIff (keys : α → List K) (h : c.Sound d) (r : Checked K) (v : α × Nat) :
    (checked keys d c r).1 = some v ↔
    d.read r.request.address r.request.count = some v ∧
      ∃ tail, keys v.1 = r.first :: tail := by
  rw [(checkedSpec keys h r).1,validIff]

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.PointGet
