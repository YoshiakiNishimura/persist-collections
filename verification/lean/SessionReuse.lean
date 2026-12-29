import SessionStructure

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.PointGet
open Aeneas Aeneas.Std Result

variable {K α : Type} [LinearOrder K] {p b : Nat}
variable {c : Payload α p b} {s : Shape α K}

def Certified (s : Shape α K) (c : Payload α p b) :=
  ∀ (a : Std.U64) v, c.entries a.val = some v → structural s a v.1 = ok true

theorem emptyCertified (s : Shape α K) :
    Certified s (Payload.empty (p := p) (b := b)) := by
  simp [Certified,Payload.empty]

theorem insertCertified (h : Certified s c) {a : Std.U64} {v : α × Nat}
    (good : structural s a v.1 = ok true) : Certified s (c.insert a.val v) := by
  intro i w entry
  simp only [Payload.insert] at entry
  split at entry
  · split at entry
    next eq =>
      have same : i = a := UScalar.eq_of_val_eq eq
      have value := Option.some.inj entry
      rw [same,← value]
      exact good
    next => exact h i w entry
  · contradiction

structure Access (K : Type) where
  parent : Std.U64
  link : Checked K
  address : link.request.address = parent.val

def fast (s : Shape α K) (d : Snapshot α) (c : Payload α p b) (x : Access K) :=
  match c.entries x.link.request.address with
  | some v => ok (validate s.keys x.link.first (some v),c)
  | none => inspectPage s x.parent d c x.link

theorem fastEq (h : Certified s c) (d : Snapshot α) (x : Access K) :
    fast s d c x = inspectPage s x.parent d c x.link := by
  unfold fast
  cases hit : c.entries x.link.request.address with
  | none => rfl
  | some v =>
    have good := h x.parent v (by rw [← x.address]; exact hit)
    unfold inspectPage checked fetch
    rw [hit]
    dsimp only
    unfold validate
    simp only [Option.filter]
    split <;> simp [good]

theorem fetchCertified (h : Certified s c) (d : Snapshot α) (x : Access K)
    (read : (fetch d c x.link.request).1 = some v)
    (good : structural s x.parent v.1 = ok true) :
    Certified s (fetch d c x.link.request).2 := by
  unfold fetch at *
  split
  · exact h
  next miss =>
    rw [miss] at read
    split
    · exact h
    next w disk =>
      rw [disk] at read
      have same : w = v := Option.some.inj read
      subst w
      dsimp only
      split
      · rw [x.address]; exact insertCertified h good
      · exact h

theorem inspectCertified (h : Certified s c) (d : Snapshot α) (x : Access K) :
    ∃ value next, inspectPage s x.parent d c x.link = ok (value,next) ∧ Certified s next := by
  unfold inspectPage
  dsimp only
  cases eq : (checked s.keys d c x.link).1 with
  | none => exact ⟨none,c,rfl,h⟩
  | some v =>
    obtain ⟨good,e⟩ := structuralTotal s x.parent v.1
    cases good with
    | false => exact ⟨none,c,by simp [e],h⟩
    | true =>
      unfold checked at eq
      dsimp only at eq
      cases valid : validate s.keys x.link.first (fetch d c x.link.request).1 with
      | none => rw [valid] at eq; contradiction
      | some w =>
        rw [valid] at eq
        have same : w = v := Option.some.inj eq
        subst w
        have read := ((validIff _ _ _ _).mp valid).1
        exact ⟨some v,(checked s.keys d c x.link).2,by simp [e],by
          simpa only [checked,valid] using fetchCertified h d x read e⟩

def sequenceReads (step : Payload α p b → Access K →
    Result (Option (α × Nat) × Payload α p b)) (c : Payload α p b) :
    List (Access K) → Result (List (Option (α × Nat)) × Payload α p b)
  | [] => ok ([],c)
  | x::xs => step c x >>= fun pair =>
      sequenceReads step pair.2 xs >>= fun tail => ok (pair.1 :: tail.1,tail.2)

theorem reuseTrace (h : Certified s c) (d : Snapshot α) (xs : List (Access K)) :
    sequenceReads (fast s d) c xs =
    sequenceReads (fun pool x => inspectPage s x.parent d pool x.link) c xs := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨value,next,step,cert⟩ := inspectCertified h d x
    simp [sequenceReads,fastEq h,step,ih cert]

-- Root admission uses the same validated insertion before any probes.
theorem seededTrace (s : Shape α K) (d : Snapshot α) (a : Std.U64) (v : α × Nat)
    (valid : structural s a v.1 = ok true) (xs : List (Access K)) :
    let seed := (Payload.empty (p := p) (b := b)).insert a.val v
    sequenceReads (fast s d) seed xs =
      sequenceReads (fun pool x => inspectPage s x.parent d pool x.link) seed xs :=
  reuseTrace (insertCertified (emptyCertified s) valid) d xs

theorem fastAccepted {d : Snapshot α} (cert : Certified s c) (sound : c.Sound d)
    (x : Access K) (v : α × Nat) :
    (∃ next, fast s d c x = ok (some v,next)) ↔
      d.read x.parent.val x.link.request.count = some v ∧
      (∃ tail, s.keys v.1 = x.link.first :: tail) ∧
      (s.keys v.1).length ≤ 16 ∧ (s.keys v.1).Pairwise (· < ·) ∧
      ∀ a ∈ s.children v.1, a.val < x.parent.val := by
  rw [fastEq cert]
  exact inspectSpec s x.parent sound x.link x.address v

-- Even equal addresses can identify different pages across snapshots.
-- Each cache must be sound for its own view. Project values, not page IDs.
theorem independentViews {old new : Snapshot α} {other : Payload α p b}
    (baseCert : Certified s c) (baseSound : c.Sound old)
    (tipCert : Certified s other) (tipSound : other.Sound new)
    (x y : Access K) {β : Type} (project : α → β) :
    (∃ a b' left right, fast s old c x = ok (some a,left) ∧
      fast s new other y = ok (some b',right) ∧ project a.1 ≠ project b'.1) ↔
    (∃ a b' left right,
      inspectPage s x.parent old (Payload.empty (p := p) (b := b)) x.link = ok (some a,left) ∧
      inspectPage s y.parent new (Payload.empty (p := p) (b := b)) y.link = ok (some b',right) ∧
      project a.1 ≠ project b'.1) := by
  have same {d : Snapshot α} {pool : Payload α p b} (h : Certified s pool)
      (valid : pool.Sound d) (r : Access K) (v : α × Nat) :
      (∃ t, fast s d pool r = ok (some v,t)) ↔
      (∃ t, inspectPage s r.parent d (Payload.empty (p := p) (b := b)) r.link = ok (some v,t)) :=
    (fastAccepted h valid r v).trans
      (inspectSpec s r.parent (emptySound d) r.link r.address v).symm
  constructor
  · rintro ⟨a,z,l,r,oldRead,newRead,diff⟩
    obtain ⟨u,h⟩ := (same baseCert baseSound x a).mp ⟨l,oldRead⟩
    obtain ⟨v,k⟩ := (same tipCert tipSound y z).mp ⟨r,newRead⟩
    exact ⟨a,z,u,v,h,k,diff⟩
  · rintro ⟨a,z,l,r,oldRead,newRead,diff⟩
    obtain ⟨u,h⟩ := (same baseCert baseSound x a).mpr ⟨l,oldRead⟩
    obtain ⟨v,k⟩ := (same tipCert tipSound y z).mpr ⟨r,newRead⟩
    exact ⟨a,z,u,v,h,k,diff⟩

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.PointGet
