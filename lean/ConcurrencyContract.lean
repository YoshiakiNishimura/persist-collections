-- Single-key COW read/modify/write at the publication boundary.
-- Versions are never reused. A successful anchor CAS identifies a snapshot.
namespace PersistCollections.Contracts
inductive Mode where
  | owner | external | internal | mvcc

variable {K V : Type} [DecidableEq K]
abbrev State (K V : Type) := K → Option V
structure Edit (K V : Type) where
  key : K
  rule : Option V → Option V

def install (now : State K V) (e : Edit K V) (value : Option V) : State K V :=
  fun k => if k = e.key then value else now k

def serial (now : State K V) (e : Edit K V) :=
  install now e (e.rule (now e.key))

-- For exclusive access the tree still validates the captured generation.
-- KeyRange certification of a single read and write needs point agreement.
def certified (m : Mode) (versions : Nat → State K V) (base current : Nat)
    (e : Edit K V) : Prop :=
  match m with
  | .owner | .external | .internal => base = current
  | .mvcc => versions base e.key = versions current e.key

theorem updateExact (m : Mode) (versions : Nat → State K V) (b c : Nat)
    (e : Edit K V) (ok : certified m versions b c e) :
    install (versions c) e (e.rule (versions b e.key)) = serial (versions c) e := by
  have same : versions b e.key = versions c e.key := by
    cases m <;> simp only [certified] at ok <;> simp [ok]
  rw [same]
  rfl

-- Arbitrarily many successful publications, conflicts and retries. The
-- accumulator records only committed edits in actual publication order.
inductive History (s : State K V) : List (Edit K V) → State K V → Prop
  | start : History s [] s
  | reject {es now} (h : History s es now) (e : Edit K V) : History s es now
  | accept {es} (m : Mode) (versions : Nat → State K V) (b c : Nat) (e : Edit K V)
      (h : History s es (versions c)) (ok : certified m versions b c e) :
      History s (es ++ [e]) (install (versions c) e (e.rule (versions b e.key)))

theorem serializable {s now : State K V} {es : List (Edit K V)}
    (h : History s es now) : now = es.foldl serial s := by
  induction h with
  | start => rfl
  | reject _ _ ih => exact ih
  | accept m versions b c e _ ok ih =>
    rw [updateExact m versions b c e ok, List.foldl_append, ← ih]
    rfl

theorem sameOrder {s a b : State K V} {es : List (Edit K V)}
    (ha : History s es a) (hb : History s es b) : a = b :=
  (serializable ha).trans (serializable hb).symm

theorem disjoint (s : State K V) (x y : Edit K V) (ne : x.key ≠ y.key) :
    serial (serial s x) y = serial (serial s y) x := by
  funext k
  by_cases hx : k = x.key
  · simp [serial,install,hx,ne,Ne.symm ne]
  · simp [serial,install,hx,ne,Ne.symm ne]

omit [DecidableEq K] in
theorem lostUpdateRejected (versions : Nat → State K V) (b c : Nat) (e : Edit K V)
    (changed : versions b e.key ≠ versions c e.key) (m : Mode) :
    ¬ certified m versions b c e := by
  intro ok
  apply changed
  cases m <;> simp only [certified] at ok <;> simp [ok]

#print axioms serializable
#print axioms disjoint
#print axioms lostUpdateRejected
end PersistCollections.Contracts
