import Std

namespace ValueRepresentation

variable {V B D : Type} [DecidableEq B] [DecidableEq D]

structure Codec (V B D : Type) where
  encode : V → B
  decode : B → Option V
  digest : B → D
  roundtrip : ∀ v, decode (encode v) = some v

inductive Mode where
  | direct
  | internal (key : Nat)
  | external (id : Nat)
  | content

inductive Address (D : Type) where
  | tree (key : Nat)
  | file (id : Nat)
  | hash (d : D)
  deriving DecidableEq

abbrev Heap (B D : Type) := Address D → Option B

inductive Handle (V D : Type) where
  | inline (v : V)
  | ref (a : Address D) (d : D)

def locate (m : Mode) (d : D) : Option (Address D) :=
  match m with
  | .direct => none
  | .internal k => some (.tree k)
  | .external i => some (.file i)
  | .content => some (.hash d)

def reusable : Address D → Bool
  | .hash _ => true
  | _ => false

-- The heap is scoped to a store and schema. Model successful durable publication.
def publish (s : Heap B D) (a : Address D) (b : B) : Option (Heap B D) :=
  match s a with
  | none => some (fun k => if k = a then some b else s k)
  | some old => if reusable a && decide (old = b) then some s else none

variable (c : Codec V B D)

def store (m : Mode) (s : Heap B D) (v : V) : Option (Heap B D × Handle V D) :=
  let b := c.encode v
  let d := c.digest b
  match locate m d with
  | none => some (s, .inline v)
  | some a => (publish s a b).map fun t => (t, .ref a d)

def resolve (s : Heap B D) : Handle V D → Option V
  | .inline v => some v
  | .ref a d => (s a).bind fun b => if c.digest b = d then c.decode b else none

def Extends (s t : Heap B D) : Prop := ∀ a b, s a = some b → t a = some b

theorem published {s t : Heap B D} {a : Address D} {b : B}
    (h : publish s a b = some t) : t a = some b ∧ Extends s t := by
  unfold publish at h
  split at h
  next e =>
    cases h
    refine ⟨by simp, ?_⟩
    intro k x hx
    have ne : k ≠ a := by intro eq; subst k; simp [e] at hx
    simp [ne, hx]
  next old e =>
    split at h
    next ok =>
      cases h
      simp at ok
      exact ⟨by rw [e, ok.2], fun _ _ hx => hx⟩
    next => contradiction

theorem roundtrip {m : Mode} {s t : Heap B D} {v : V} {r : Handle V D}
    (h : store c m s v = some (t,r)) : resolve c t r = some v ∧ Extends s t := by
  simp only [store] at h
  split at h
  · cases h
    exact ⟨rfl, fun _ _ hx => hx⟩
  next a _ =>
    cases hu : publish s a (c.encode v) with
    | none => simp [hu] at h
    | some u =>
      rw [hu] at h
      have eq := Option.some.inj h
      cases eq
      obtain ⟨atAddr, ext⟩ := published hu
      exact ⟨by simp [resolve, atAddr,c.roundtrip], ext⟩

omit [DecidableEq B] in
theorem preserved {s t : Heap B D} (ext : Extends s t) {r : Handle V D} {v : V}
    (h : resolve c s r = some v) : resolve c t r = some v := by
  cases r with
  | inline => exact h
  | ref a d =>
    cases e : s a with
    | none => simp [resolve,e] at h
    | some b => simpa only [resolve,ext a b e] using (show
        (some b).bind (fun x => if c.digest x = d then c.decode x else none) = some v
        from by simpa only [resolve,e] using h)

theorem available (m : Mode) (s : Heap B D) (v : V)
    (fresh : ∀ a, locate m (c.digest (c.encode v)) = some a → s a = none) :
    ∃ t r, store c m s v = some (t,r) := by
  simp only [store]
  split
  · exact ⟨_,_,rfl⟩
  next a e => simp [publish, fresh a e]

theorem reuse (s : Heap B D) (v : V)
    (h : s (.hash (c.digest (c.encode v))) = some (c.encode v)) :
    ∃ r, store c .content s v = some (s,r) := by
  simp [store,locate,publish,h,reusable]

theorem collision (s : Heap B D) (v : V) (old : B)
    (h : s (.hash (c.digest (c.encode v))) = some old) (ne : old ≠ c.encode v) :
    store c .content s v = none := by
  simp [store,locate,publish,h,ne,reusable]

#print axioms roundtrip
#print axioms preserved
inductive Writes : Heap B D → Heap B D → Prop where
  | nil (s) : Writes s s
  | step {s t u m v r} : Writes s t → store c m t v = some (u,r) → Writes s u

theorem afterWrites {s t u : Heap B D} {m : Mode} {v : V} {r : Handle V D}
    (first : store c m s v = some (t,r)) (rest : Writes c t u) :
    resolve c u r = some v := by
  induction rest with
  | nil => exact (roundtrip c first).1
  | step _ h ih => exact preserved c (roundtrip c h).2 ih

#print axioms afterWrites
end ValueRepresentation
