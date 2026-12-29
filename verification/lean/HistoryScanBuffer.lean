import Generated.Funs

namespace PersistCollectionsProofKernel.HistoryScanBuffer
open Aeneas Aeneas.Std Result

abbrev Buffer (α : Type) := alloc.vec.Vec α
variable {α : Type}

theorem refused (v : Buffer α) (entry : α) :
    history_gc.push_if_ready v entry false = ok (false,v) := rfl

theorem accepted (v : Buffer α) (entry : α) (room : v.val.length < Usize.max) :
    ∃ w, history_gc.push_if_ready v entry true = ok (true,w) ∧
      w.val = v.val ++ [entry] := by
  have spec := alloc.vec.Vec.push_spec v entry room
  cases e : v.push entry with
  | ret w =>
    rw [e] at spec
    simp at spec
    exact ⟨w,by simp [history_gc.push_if_ready,e],spec⟩
  | _ => rw [e] at spec; simp at spec

-- Each list is a projection of the directory events. An absent entry
-- requires no allocation, including live pins in manual watermark mode.
def scan (ready : Buffer α → Bool) :
    List (Option α) → Buffer α → Result (Option (Buffer α))
  | [], v => ok (some v)
  | none::events, v => scan ready events v
  | some x::events, v =>
    history_gc.push_if_ready v x (ready v) >>= fun pair =>
      if pair.1 then scan ready events pair.2 else ok none

theorem completeOrAbort (ready : Buffer α → Bool)
    (space : ∀ v, ready v = true → v.val.length < Usize.max)
    (events : List (Option α)) (v : Buffer α) :
    scan ready events v = ok none ∨ ∃ w, scan ready events v = ok (some w) ∧
      w.val = v.val ++ events.filterMap id := by
  induction events generalizing v with
  | nil => exact Or.inr ⟨v,rfl,by simp⟩
  | cons entry events ih =>
    cases entry with
    | none => simpa [scan] using ih v
    | some x =>
      cases h : ready v with
      | false => exact Or.inl (by simp [scan,h,refused])
      | true =>
        obtain ⟨w,step,eq⟩ := accepted v x (space v h)
        rcases ih w with abort | ⟨out,done,vals⟩
        · exact Or.inl (by simp [scan,h,step,abort])
        · exact Or.inr ⟨out,by simp [scan,h,step,done],by simp [vals,eq]⟩

inductive Kind where
  | pin | stale | delta | stage
deriving DecidableEq

-- The entry type is allowed to differ between buckets, e.g. a generation
-- for a live pin versus a file handle for a staged delta.
variable {Item : Kind → Type}
abbrev Buckets (Item : Kind → Type) := (k : Kind) → Buffer (Item k)
abbrev Event (Item : Kind → Type) := Sigma Item

def select (k : Kind) (event : Event Item) : Option (Item k) :=
  if eq : event.1 = k then some (eq ▸ event.2) else none

def gather (ready : Buckets Item → Kind → Bool) :
    List (Event Item) → Buckets Item → Result (Option (Buckets Item))
  | [], state => ok (some state)
  | ⟨k,x⟩::events, state =>
    history_gc.push_if_ready (state k) x (ready state k) >>= fun pair =>
      if pair.1 then gather ready events (Function.update state k pair.2) else ok none

theorem allBuckets (ready : Buckets Item → Kind → Bool)
    (space : ∀ state k, ready state k = true → (state k).val.length < Usize.max)
    (events : List (Event Item)) (state : Buckets Item) :
    gather ready events state = ok none ∨ ∃ out, gather ready events state = ok (some out) ∧
      ∀ k, (out k).val = (state k).val ++ events.filterMap (select k) := by
  induction events generalizing state with
  | nil => exact Or.inr ⟨state,rfl,by simp⟩
  | cons event events ih =>
    obtain ⟨k,x⟩ := event
    cases h : ready state k with
    | false => exact Or.inl (by simp [gather,h,refused])
    | true =>
      obtain ⟨w,step,eq⟩ := accepted (state k) x (space state k h)
      rcases ih (Function.update state k w) with abort | ⟨out,done,vals⟩
      · exact Or.inl (by simp [gather,h,step,abort])
      · refine Or.inr ⟨out,by simp [gather,h,step,done],?_⟩
        intro j
        rw [vals]
        by_cases same : k = j
        · subst j; simp [select,eq]
        · simp [select,same,Ne.symm same]

-- A speculative reserve may fail. Compare only completed scans,
-- leaving the abort path covered by completeOrAbort.
theorem sameInventory (a b : Buffer α → Bool)
    (ha : ∀ v, a v = true → v.val.length < Usize.max)
    (hb : ∀ v, b v = true → v.val.length < Usize.max)
    (events : List (Option α)) (v x y : Buffer α)
    (sx : scan a events v = ok (some x))
    (sy : scan b events v = ok (some y)) : x.val = y.val := by
  have left := completeOrAbort a ha events v
  have right := completeOrAbort b hb events v
  simp [sx] at left
  simp [sy] at right
  exact left.trans right.symm

end PersistCollectionsProofKernel.HistoryScanBuffer
