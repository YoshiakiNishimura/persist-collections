import HistoryGapBuffer

namespace PersistCollectionsProofKernel.HistoryGapReserve
open Aeneas Aeneas.Std Result HistoryLinks HistoryGaps HistoryGapBuffer

abbrev Reserve := Buffer → Bool

def ready (reserve : Reserve) (v : Buffer) (u l : K) :=
  if u.val = l.val + 2 then reserve v else true

theorem adapter (reserve : Reserve) (v : Buffer) (u l : K) (lt : l.val < u.val) :
    ∃ gap, history_gc.mark_gap u l = ok gap ∧
      (gap.isNone || reserve v) = ready reserve v u l := by
  obtain ⟨gap,e,val⟩ := gapSpec u l lt
  refine ⟨gap,e,?_⟩
  cases gap <;> split at val <;> simp_all [ready]

theorem failed (v : Buffer) (u l : K) :
    history_gc.try_record_gap v u l false = ok (false,v) := rfl

-- Only successful completion delivers a buffer to pin validation and sweep.
def attempt (reserve : Reserve) : List K → K → Buffer → Result (Option Buffer)
  | [], _, v => ok (some v)
  | l::ls, u, v =>
    history_gc.try_record_gap v u l (ready reserve v u l) >>= fun pair =>
      if pair.1 then attempt reserve ls l pair.2 else ok none

theorem safe (reserve : Reserve) (honest : ∀ v, reserve v = true → v.val.length < Usize.max)
    (ls : List K) (u : K) (v : Buffer)
    (desc : (u.val :: ls.map UScalar.val).Pairwise (· > ·)) :
    attempt reserve ls u v = ok none ∨
    ∃ w, attempt reserve ls u v = ok (some w) ∧ collect ls u v = ok w := by
  induction ls generalizing u v with
  | nil => exact Or.inr ⟨v,rfl,rfl⟩
  | cons l ls ih =>
    obtain ⟨lower,tail⟩ := List.pairwise_cons.mp desc
    have lt : l.val < u.val := lower _ (by simp)
    cases e : ready reserve v u l with
    | false => exact Or.inl (by simp [attempt,e,failed])
    | true =>
      have space : u.val = l.val + 2 → v.val.length < Usize.max := by
        intro skip
        exact honest v (by simpa [ready,skip] using e)
      obtain ⟨w,step,_⟩ := HistoryGapBuffer.append v u l lt space
      rcases ih l w tail with abort | ⟨out,run,same⟩
      · exact Or.inl (by simp [attempt,e,history_gc.try_record_gap,step,abort])
      · exact Or.inr ⟨out,by simp [attempt,e,history_gc.try_record_gap,step,run],
          by simp [collect,step,same]⟩

theorem protectedOrAbort {read : Node → Option Node} {stop : K} {x last : Node}
    (reserve : Reserve) (honest : ∀ v, reserve v = true → v.val.length < Usize.max)
    (ls : List K) (done : walk read stop x = some (last,ls.map UScalar.val))
    (empty : Buffer) (init : empty.val = [])
    (space : (gaps x.generation.val (ls.map UScalar.val)).length + 1 <
      2 ^ UScalarTy.Usize.numBits) :
    attempt reserve ls x.generation empty = ok none ∨
    ∃ w, attempt reserve ls x.generation empty = ok (some w) ∧
      ∀ g, history_gc.trace_contains stop x.generation (asSlice w) g =
        ok (decide (g.val ∈ ls.map UScalar.val)) := by
  obtain ⟨_,sorted,bounds,_⟩ := walk_spec read stop x last _ done
  have desc := List.pairwise_cons.mpr ⟨fun g hg => (bounds g hg).2,sorted⟩
  rcases safe reserve honest ls x.generation empty desc with abort | ⟨w,run,same⟩
  · exact Or.inl abort
  obtain ⟨out,eq,lookup⟩ := complete ls done empty init space
  rw [same] at eq
  have equal : w = out := by simpa using eq
  exact Or.inr ⟨w,run,equal.symm ▸ lookup⟩

end PersistCollectionsProofKernel.HistoryGapReserve
