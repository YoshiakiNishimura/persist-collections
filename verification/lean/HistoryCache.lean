import DurableGeneration

namespace PersistCollectionsProofKernel.HistoryCache
open Aeneas Aeneas.Std Result

variable {α : Type}

-- The logical stamp is a ghost field recording where the cached value came from.
structure Cache (α : Type) where
  physical : Std.U64
  logical : Std.U64
  value : α

def Aligned (s : Cache α) := s.physical = s.logical

inductive Event (α : Type) where
  | failed (observed : Std.U64)
  | refresh (stamp : Std.U64) (value : α)
  | compact (stamp : Std.U64)
  | publish (stamp : Std.U64) (value : α)

def step (s : Cache α) : Event α → Cache α
  | .failed _ => s
  | .refresh g v | .publish g v => ⟨g,g,v⟩
  | .compact g => ⟨g,g,s.value⟩

theorem aligned {s : Cache α} (ok : Aligned s) (events : List (Event α)) :
    Aligned (events.foldl step s) := by
  induction events generalizing s with
  | nil => exact ok
  | cons e es ih =>
    apply ih
    cases e <;> simp [step,Aligned] at *; assumption

theorem failures (s : Cache α) (observed : List Std.U64) :
    (observed.map Event.failed).foldl step s = s := by
  induction observed with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem authorized {s : Cache α} (ok : Aligned s) (events : List (Event α))
    (root next : Std.U64) :
    let cached := events.foldl step s
    committed_generation root cached.physical = Result.ok (.Ok next) ↔
      cached.logical.val = root.val ∧ next.val = root.val + 1 := by
  intro cached
  rw [durable_success,show cached.physical = cached.logical from aligned ok events]

theorem stale {s : Cache α} (same : Aligned s) (observed : List Std.U64)
    (root next : Std.U64) (lt : s.logical.val < root.val) :
    committed_generation root ((observed.map Event.failed).foldl step s).physical ≠
      ok (.Ok next) := by
  unfold Aligned at same
  rw [failures,ne_eq,durable_success]
  exact fun h => (Nat.ne_of_lt lt) (same ▸ h.1)

-- Both paths use the same extracted Rust primitive. The subfield path
-- retains the logical value and returns the actual compaction statistics.
theorem failedInstall {T R E : Type} (s : T) (err : E) :
    publish_staged (R := R) s (.Err err) = ok (.Err err,s) := by rfl

theorem installed {T R E : Type} (s next : T) (output : R) :
    publish_staged (E := E) s (.Ok (next,output)) = ok (.Ok output,next) := by rfl

def compactField {R E : Type} (s : Cache α)
    (result : core.result.Result (Std.U64 × R) E) :
    Result (core.result.Result R E × Cache α) := do
  let (out,g) ← publish_staged s.physical result
  match out with
  | .Ok stats => ok (.Ok stats,⟨g,g,s.value⟩)
  | .Err err => ok (.Err err,{s with physical := g})

theorem compactError {R E : Type} (s : Cache α) (err : E) :
    compactField (R := R) s (.Err err) = ok (.Err err,s) := by
  simp only [compactField,failedInstall,bind_ok,uncurry]

theorem compactSuccess {R E : Type} (s : Cache α) (next : Std.U64) (stats : R) :
    compactField (E := E) s (.Ok (next,stats)) =
      ok (.Ok stats,step s (.compact next)) := by
  simp only [compactField,installed,bind_ok,uncurry,step]

def actual (s : Cache α) (e : Event α) :
    Result (core.result.Result Unit Std.U64 × Cache α) :=
  match e with
  | .failed observed => publish_staged s (.Err observed)
  | .refresh g v | .publish g v => publish_staged s (.Ok (⟨g,g,v⟩,()))
  | .compact g => compactField s (.Ok (g,()))

def replay (s : Cache α) : List (Event α) → Result (Cache α)
  | [] => ok s
  | e::es => do
    let (_,next) ← actual s e
    replay next es

theorem replay_eq (s : Cache α) (es : List (Event α)) :
    replay s es = ok (es.foldl step s) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    rw [replay,List.foldl_cons]
    cases e <;> simp only [actual,failedInstall,installed,compactSuccess,bind_ok,uncurry,step,ih]

theorem replay_guard {s : Cache α} (same : Aligned s) (es : List (Event α))
    (root next : Std.U64) :
    (do
      let cache ← replay s es
      committed_generation root cache.physical) = ok (.Ok next) ↔
      (es.foldl step s).logical.val = root.val ∧ next.val = root.val + 1 := by
  rw [replay_eq,bind_ok]
  exact authorized same es root next

-- A no-op observes the current generation. It never invokes successor
-- arithmetic, even at the maximum physical generation.
theorem observe (current expected observed : Std.U64) :
    observe_generation current expected = ok (some observed) ↔
      expected = current ∧ observed = current := by
  unfold observe_generation
  split <;> simp_all [eq_comm]

theorem reject (current expected : Std.U64) :
    observe_generation current expected = ok none ↔ expected ≠ current := by
  unfold observe_generation
  split <;> simp_all [eq_comm]

theorem unchanged (current : Std.U64) :
    observe_generation current current = ok (some current) :=
  (observe _ _ _).mpr ⟨rfl,rfl⟩

theorem sameGuard (current expected next : Std.U64) :
    committed_generation current expected = ok (.Ok next) ↔
      observe_generation current expected = ok (some current) ∧
      next.val = current.val + 1 := by
  rw [durable_success,observe]
  simp only [and_true]
  exact and_congr (Iff.intro UScalar.eq_of_val_eq (fun eq => by rw [eq])) Iff.rfl

theorem replayObservation {s : Cache α} (same : Aligned s) (es : List (Event α))
    (current observed : Std.U64) :
    (do
      let cache ← replay s es
      observe_generation current cache.physical) = ok (some observed) ↔
      (es.foldl step s).logical = current ∧ observed = current := by
  rw [replay_eq,bind_ok,observe,show (es.foldl step s).physical =
    (es.foldl step s).logical from aligned same es]

end PersistCollectionsProofKernel.HistoryCache
