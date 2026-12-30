namespace PersistCollections.SnapshotCapture

/-- One successful write. Only the accepted prefix reaches the device. -/
structure Chunk where
  offered : List UInt8
  accepted : Nat
  reserved : Bool

def payload (s : Chunk) := s.offered.take s.accepted

def mirror (limit : Nat) (saved : Option (List UInt8)) (s : Chunk) :=
  saved.bind fun bs =>
    if s.reserved && (bs.length + (payload s).length ≤ limit) then
      some (bs ++ payload s)
    else none

theorem exact (limit : Nat) (xs : List Chunk) (disk : List UInt8)
    (saved : Option (List UInt8))
    (inv : ∀ b, saved = some b → b = disk ∧ b.length ≤ limit) :
    ∀ b, xs.foldl (mirror limit) saved = some b →
      b = disk ++ (xs.map payload).flatten ∧ b.length ≤ limit := by
  induction xs generalizing saved disk with
  | nil => simpa using inv
  | cons x xs ih =>
    have step : ∀ b, mirror limit saved x = some b →
        b = disk ++ payload x ∧ b.length ≤ limit := by
      cases saved with
      | none => simp [mirror]
      | some a =>
        have h := (inv a rfl).1
        subst a
        intro b
        simp only [mirror, Option.bind]
        split <;> simp_all
        rintro rfl
        simp_all
    simpa using ih (disk ++ payload x) (mirror limit saved x) step

/-- No bytes escape if publication failed or its outcome is uncertain. -/
def result (confirmed : Bool) (limit : Nat) (xs : List Chunk) :=
  if confirmed then xs.foldl (mirror limit) (some []) else none

theorem published (confirmed : Bool) (limit : Nat) (xs : List Chunk) (b : List UInt8)
    (h : result confirmed limit xs = some b) :
    confirmed = true ∧ b = (xs.map payload).flatten ∧ b.length ≤ limit := by
  cases confirmed with
  | false => simp [result] at h
  | true =>
    have e := exact limit xs [] (some []) (by simp) b (by simpa [result] using h)
    simpa using e
end PersistCollections.SnapshotCapture

namespace PersistCollections.SnapshotCapture

/-- A buffer flush groups adjacent byte fragments without reordering them. -/
theorem regroup (groups : List (List (List UInt8))) :
    (groups.map List.flatten).flatten = groups.flatten.flatten := by
  induction groups with
  | nil => rfl
  | cons g gs ih => simp [ih]

/-- When a confirmed capture spans the grouped output, it also matches the
    original ungrouped byte stream, independently of short write boundaries. -/
theorem groupedPublished (groups : List (List (List UInt8))) (limit : Nat)
    (xs : List Chunk) (b : List UInt8)
    (drained : (xs.map payload).flatten = (groups.map List.flatten).flatten)
    (h : result true limit xs = some b) :
    b = groups.flatten.flatten ∧ b.length ≤ limit := by
  have e := (published true limit xs b h).2
  exact ⟨e.1.trans (drained.trans (regroup groups)), e.2⟩

end PersistCollections.SnapshotCapture
