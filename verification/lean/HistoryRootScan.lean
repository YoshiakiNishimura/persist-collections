import HistoryGapReserve
import HistoryScanBuffer
import HistoryHolders

namespace PersistCollectionsProofKernel.HistoryRootScan
open Aeneas Aeneas.Std Result HistoryLinks HistoryGapBuffer HistoryGapReserve HistoryGaps

-- Probe traces prepend, while Rust appends live roots in discovery order.
def events (xs : List HistoryPins.Probe) :=
  xs.reverse.map fun p => if p.2 then none else some p.1

theorem projected {xs pins o} (scan : HistoryPins.Scan xs pins o) :
    ((events xs).filterMap id).map UScalar.val = pins := by
  induction scan with
  | empty => rfl
  | step _ g free active z probe ih =>
    have flag := (HistoryPins.probe_spec _ _ _ _ _ probe).1
    cases free <;> simp [events,flag] at ih ⊢ <;> simp [ih]

theorem rootsOrAbort {xs pins o} (scan : HistoryPins.Scan xs pins o)
    (ready : Buffer → Bool) (room : ∀ v, ready v = true → v.val.length < Usize.max)
    (v : Buffer) (init : v.val = []) :
    HistoryScanBuffer.scan ready (events xs) v = ok none ∨
      ∃ p, HistoryScanBuffer.scan ready (events xs) v = ok (some p) ∧
        p.val.map UScalar.val = pins := by
  rcases HistoryScanBuffer.completeOrAbort ready room (events xs) v with abort | ⟨p,h,e⟩
  · exact Or.inl abort
  exact Or.inr ⟨p,h,by rw [e,init,List.nil_append,projected scan]⟩

theorem busyRoots {xs pins o} (scan : HistoryPins.Scan xs pins o)
    (ready : Buffer → Bool) (room : ∀ v, ready v = true → v.val.length < Usize.max)
    (v : Buffer) (init : v.val = []) (p : Buffer)
    (filled : HistoryScanBuffer.scan ready (events xs) v = ok (some p)) (g : K) :
    g ∈ (asSlice p).val ↔ (g,false) ∈ xs := by
  rcases rootsOrAbort scan ready room v init with abort | ⟨q,h,e⟩
  · simp [filled] at abort
  rw [filled] at h
  have eq : p = q := by simpa using h
  subst q
  rw [← HistoryPins.membership scan,← e]
  have values : (asSlice p).val = p.val := by simp [asSlice]
  rw [values]
  constructor
  · exact fun mem => List.mem_map.mpr ⟨g,mem,rfl⟩
  · intro mem
    obtain ⟨k,hk,same⟩ := List.mem_map.mp mem
    have : k = g := by scalar_tac
    exact this ▸ hk

theorem accepted {xs pins o} (scan : HistoryPins.Scan xs pins o)
    (ready : Buffer → Bool) (room : ∀ v, ready v = true → v.val.length < Usize.max)
    (v : Buffer) (init : v.val = []) (p : Buffer)
    (filled : HistoryScanBuffer.scan ready (events xs) v = ok (some p))
    {read : Node → Option Node} {stop : K} {x last : Node}
    (reserve : Reserve) (honest : ∀ w, reserve w = true → w.val.length < Usize.max)
    (ls : List K) (done : walk read stop x = some (last,ls.map UScalar.val))
    (empty : Buffer) (blank : empty.val = [])
    (space : (gaps x.generation.val (ls.map UScalar.val)).length + 1 <
      2 ^ UScalarTy.Usize.numBits) (w : Buffer)
    (built : attempt reserve ls x.generation empty = ok (some w)) :
    history_gc.trace_accepts stop x.generation (asSlice w) (asSlice p) = ok true ↔
      ∀ g, (g,false) ∈ xs → g.val = x.generation.val ∨ g.val ∈ ls.map UScalar.val := by
  rw [extractedRoots reserve honest ls done empty blank space w built]
  simp only [ok.injEq,List.all_eq_true,decide_eq_true_eq,
    busyRoots scan ready room v init p filled]

-- A root released after its probe still invalidates this pass. A fresh
-- scan may omit it, but validation cannot use a later holder count.
theorem rejected {xs pins o} (scan : HistoryPins.Scan xs pins o)
    (ready : Buffer → Bool) (room : ∀ v, ready v = true → v.val.length < Usize.max)
    (v : Buffer) (init : v.val = []) (p : Buffer)
    (filled : HistoryScanBuffer.scan ready (events xs) v = ok (some p))
    {read : Node → Option Node} {stop : K} {x last : Node}
    (reserve : Reserve) (honest : ∀ w, reserve w = true → w.val.length < Usize.max)
    (ls : List K) (done : walk read stop x = some (last,ls.map UScalar.val))
    (empty : Buffer) (blank : empty.val = [])
    (space : (gaps x.generation.val (ls.map UScalar.val)).length + 1 <
      2 ^ UScalarTy.Usize.numBits) (w : Buffer)
    (built : attempt reserve ls x.generation empty = ok (some w)) :
    history_gc.trace_accepts stop x.generation (asSlice w) (asSlice p) = ok false ↔
      ∃ g, (g,false) ∈ xs ∧ g.val ≠ x.generation.val ∧ g.val ∉ ls.map UScalar.val := by
  rw [extractedRoots reserve honest ls done empty blank space w built]
  simp [List.all_eq_false,busyRoots scan ready room v init p filled,not_or]

open HistoryHolders HistoryUnique HistoryNames

-- After the last invalid holder closes, even a reader that closes
-- during the retry cannot cause a spurious off-chain rejection.
theorem retry {xs pins o a d} (ps : Probes a xs d) (scan : HistoryPins.Scan xs pins o)
    (ready : Buffer → Bool) (room : ∀ v, ready v = true → v.val.length < Usize.max)
    (v : Buffer) (init : v.val = []) (p : Buffer)
    (filled : HistoryScanBuffer.scan ready (events xs) v = ok (some p))
    {read : Node → Option Node} {stop : K} {x last : Node}
    (reserve : Reserve) (honest : ∀ w, reserve w = true → w.val.length < Usize.max)
    (ls : List K) (done : walk read stop x = some (last,ls.map UScalar.val))
    (empty : Buffer) (blank : empty.val = [])
    (space : (gaps x.generation.val (ls.map UScalar.val)).length + 1 <
      2 ^ UScalarTy.Usize.numBits) (w : Buffer)
    (built : attempt reserve ls x.generation empty = ok (some w))
    (valid : ∀ g, live a g → g.val = x.generation.val ∨ g.val ∈ ls.map UScalar.val) :
    history_gc.trace_accepts stop x.generation (asSlice w) (asSlice p) = ok true := by
  apply (accepted scan ready room v init p filled reserve honest ls done empty blank space w built).mpr
  exact fun g busy => valid g ((bounds ps g).2.1 busy)

-- A release between probes can cause conservative retention. It cannot
-- leave a continuing reader outside the validated trace.
theorem survivingRoots {a xs d pins o names} (ps : Probes a xs d)
    (scan : HistoryPins.Scan xs pins o)
    (entries : Entries names (probeFiles xs))
    (registered : ∀ g, live a g → ∃ digits ∈ names, canonical digits g)
    (ready : Buffer → Bool) (room : ∀ v, ready v = true → v.val.length < Usize.max)
    (v : Buffer) (init : v.val = []) (p : Buffer)
    (filled : HistoryScanBuffer.scan ready (events xs) v = ok (some p))
    {read : Node → Option Node} {stop : K} {x last : Node}
    (reserve : Reserve) (honest : ∀ w, reserve w = true → w.val.length < Usize.max)
    (ls : List K) (done : walk read stop x = some (last,ls.map UScalar.val))
    (empty : Buffer) (blank : empty.val = [])
    (space : (gaps x.generation.val (ls.map UScalar.val)).length + 1 <
      2 ^ UScalarTy.Usize.numBits) (w : Buffer)
    (built : attempt reserve ls x.generation empty = ok (some w))
    (pass : history_gc.trace_accepts stop x.generation (asSlice w) (asSlice p) = ok true) :
    ∀ g : K, (g ∈ (asSlice p).val → live a g) ∧
      (live d g → g ∈ (asSlice p).val ∧
        (g.val = x.generation.val ∨ g.val ∈ ls.map UScalar.val)) := by
  intro g
  rw [busyRoots scan ready room v init p filled]
  refine ⟨(bounds ps g).2.1,fun held => ?_⟩
  have busy := survivor ps (coverage entries registered) held
  exact ⟨busy,(accepted scan ready room v init p filled reserve honest ls done
    empty blank space w built).mp pass g busy⟩

end PersistCollectionsProofKernel.HistoryRootScan
