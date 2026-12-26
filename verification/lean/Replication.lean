import StrategyWrites

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.TypedGraph.Replication
open PersistCollections PersistCollections.BPlusTree.Cow
open RepeatedRecoveryCTL RecoveryCTL.Mode
open scoped Classical
noncomputable section

abbrev Slots := List (Option Physical.Bytes)

-- Scan present candidates, counting exact bytes against the original width.
def scan (slots : Slots) : Slots → Option Physical.Bytes
  | [] => none
  | none :: rest => scan slots rest
  | some x :: rest =>
    if slots.length / 2 < slots.count (some x) then some x else scan slots rest

def select (width : Nat) (slots : Slots) :=
  if slots.length = width then scan slots slots else none

theorem disjoint (s : Slots) {x y : Physical.Bytes} (ne : x ≠ y) :
    s.count (some x) + s.count (some y) ≤ s.length := by
  induction s with
  | nil => simp
  | cons z zs ih =>
    by_cases hx : z = some x
    · subst z; simp [ne]; omega
    by_cases hy : z = some y
    · subst z; simp [Ne.symm ne]; omega
    simp [hx,hy]; omega

theorem wins (s : Slots) (x : Physical.Bytes) (maj : s.length / 2 < s.count (some x))
    (rest : Slots) (mem : some x ∈ rest) : scan s rest = some x := by
  induction rest with
  | nil => simp at mem
  | cons a more ih =>
    cases a with
    | none => exact ih (by simpa using mem)
    | some y =>
      by_cases h : x = y
      · subst y; simp [scan,maj]
      have bound := disjoint s h
      have low : ¬ s.length / 2 < s.count (some y) := by omega
      simp only [scan,low,ite_false]
      exact ih (by simpa [h] using mem)

theorem majority {s : Slots} {k : Nat} {x : Physical.Bytes}
    (width : s.length = 2*k+1)
    (budget : s.length - s.count (some x) ≤ k) :
    select (2*k+1) s = some x := by
  simp only [select,width,ite_true]
  apply wins _ _ (by omega)
  by_contra absent
  have := List.count_eq_zero_of_not_mem absent
  omega

theorem refuse {s : Slots} {width : Nat}
    (no : ∀ x : Physical.Bytes, s.count (some x) ≤ width / 2) :
    select width s = none := by
  unfold select
  split
  · rename_i h
    suffices ∀ rest, scan s rest = none from this s
    intro rest
    induction rest with
    | nil => rfl
    | cons a more ih =>
      cases a with
      | none => exact ih
      | some y => simp [scan,h,not_lt.mpr (no y),ih]
  · rfl


/-- The payload may include any metadata. Equality is over a single
    generation envelope, never votes on its individual fields. -/
structure Group (A : Type) (expected : A) where
  k : Nat
  slots : Slots
  envelope : Physical.Bytes
  decode : Physical.Bytes → Option A
  width : slots.length = 2*k+1
  budget : slots.length - slots.count (some envelope) ≤ k
  checked : decode envelope = some expected

variable {A : Type} {expected : A}
def read (g : Group A expected) :=
  (select (2*g.k+1) g.slots).bind g.decode

theorem whole (g : Group A expected) : read g = some expected := by
  rw [read,majority g.width g.budget,Option.bind_some,g.checked]

theorem repair (g h : Group A expected) : read g = read h := by rw [whole,whole]

/-- Selecting the greatest visible generation ignores any older debris.
    The namespace is pinned before voting. Failed votes do not enter this
    comparison, so stale readable slots cannot replace an unreadable head. -/
def latest : Nat → List Nat → Nat
  | n, [] => n
  | n, m :: ms => max m (latest n ms)

theorem latest_eq (n : Nat) (debris : List Nat) (old : ∀ m ∈ debris, m ≤ n) :
    latest n debris = n := by
  induction debris with
  | nil => rfl
  | cons m ms ih =>
    rw [latest,ih (fun x h => old x (List.mem_cons_of_mem _ h))]
    exact max_eq_right (old m List.mem_cons_self)

open MigrationCTL (Window Phase Side Media)
open MigrationCTL.Phase
open MigrationCTL.Side

def visible (p : Phase) (kept : Bool) : Bool :=
  match p with
  | pinned | copying | validated | synced => false
  | switching => kept
  | activated | committed | cleanup => true

def chosen (p : Phase) (kept : Bool) : Side :=
  if visible p kept then target else source

theorem allowed (p : Phase) (kept : Bool) :
    chosen p kept ∈ MigrationCTL.choices p := by
  cases p <;> cases kept <;> simp [chosen,visible,MigrationCTL.choices]

/-- Publication numbers change on migration, logical revisions need not. -/
structure Bundle where
  generation : Nat
  metadata : Physical.Bytes
  media : Media

def bundle (w : Window) (n : Nat) (attrs : Side → Physical.Bytes) (s : Side) : Bundle :=
  ⟨if s = target then n+1 else n,attrs s,(MigrationCTL.store w s).media⟩

variable {expectedBundle : Bundle}
def openHead (n : Nat) (debris : List Nat) (g : Group Bundle expectedBundle)
    (rev : Nat) : Option (Physical.Bytes × Version State) := do
  let b ← read g
  if b.generation = latest n debris then
    return (b.metadata,⟨rev,← MigrationCTL.decode b.media⟩)
  else none

theorem recovery {w : Window} {p : Phase} {floor}
    (tr : Trace MigrationCTL.engine (w,p,running) floor)
    (kept : Bool) (n : Nat) (debris : List Nat) (old : ∀ m ∈ debris, m ≤ n)
    (attrs : Side → Physical.Bytes)
    (g : Group Bundle (bundle w n attrs (chosen p kept))) :
    let s := chosen p kept
    let head := if visible p kept then n+1 else n
    let v := MigrationCTL.version w s
    openHead head debris g v.number = some (attrs s,v) ∧
    v.value.Valid ∧ Above v floor ∧
    StrategyWrites.Safe MigrationCTL.engine w p s floor := by
  intro s head v
  have good := StrategyWrites.bridge MigrationCTL.engine tr s (allowed p kept)
  have bound : ∀ m ∈ debris, m ≤ head := by
    intro m hm
    have := old m hm
    unfold head; split <;> omega
  have matchHead : (bundle w n attrs s).generation = head := by
    unfold s head chosen; split <;> simp [bundle]
  have dec : MigrationCTL.decode (bundle w n attrs s).media = some v.value := good.2.1.1
  refine ⟨?_,good.2.1.2.1,good.2.2.1,good⟩
  unfold openHead
  rw [whole,latest_eq head debris bound]
  change (do
    let b ← some (bundle w n attrs s)
    if b.generation = head then return (b.metadata,Version.mk v.number (← MigrationCTL.decode b.media))
    else none) = some (attrs s,v)
  simp [matchHead,dec]
  rfl


/-- A length prefilter cannot discard any correct slot when the encoded
    envelope has a strict majority. Missing slots still count as faults. -/
def sizes (s : Slots) := s.map (fun b => b.map List.length)

theorem size_count (s : Slots) (x : Physical.Bytes) :
    s.count (some x) ≤ (sizes s).count (some x.length) := by
  induction s with
  | nil => simp [sizes]
  | cons a more ih =>
    have eq : sizes (a :: more) = a.map List.length :: sizes more := rfl
    rw [eq]
    by_cases h : a = some x
    · subst a; simpa using ih
    simp [h]
    by_cases e : a.map List.length = some x.length <;> simp [e] <;> omega

theorem size_majority {s : Slots} {k : Nat} {x : Physical.Bytes}
    (width : s.length = 2*k+1)
    (budget : s.length - s.count (some x) ≤ k) :
    (sizes s).length / 2 < (sizes s).count (some x.length) := by
  have cnt := size_count s x
  have len : (sizes s).length = s.length := by simp [sizes]
  omega

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.TypedGraph.Replication
