import HistoryGaps

namespace PersistCollectionsProofKernel.HistoryGapBuffer
open Aeneas Aeneas.Std Result HistoryLinks HistoryCounts HistoryGaps

abbrev Buffer := alloc.vec.Vec K
def values (v : Buffer) := v.val.map UScalar.val

theorem append (v : Buffer) (u l : K) (lt : l.val < u.val)
    (room : u.val = l.val + 2 → v.val.length < Usize.max) :
    ∃ w, history_gc.record_gap v u l = ok w ∧
      values w = values v ++ (if u.val = l.val + 2 then [l.val + 1] else []).map encode := by
  obtain ⟨out,step,eq⟩ := gapSpec u l lt
  rw [history_gc.record_gap,step,bind_ok]
  cases out with
  | none =>
    split at eq
    · contradiction
    next no => exact ⟨v,rfl,by simp [no]⟩
  | some g =>
    split at eq
    next yes =>
      have val : g.val = l.val + 1 := Option.some.inj eq
      obtain ⟨k,key,encoded⟩ := keySpec g
      have spec := alloc.vec.Vec.push_spec v k (room yes)
      cases e : v.push k with
      | ret w =>
        rw [e] at spec
        simp at spec
        exact ⟨w,by simp [key,e],by simp [values,spec,encoded,val,yes]⟩
      | _ => rw [e] at spec; simp at spec
    · contradiction

def collect : List K → K → Buffer → Result Buffer
  | [], _, v => ok v
  | l::ls, u, v => history_gc.record_gap v u l >>= collect ls l

theorem collectSpec (ls : List K) (u : K) (v : Buffer)
    (desc : (u.val :: ls.map UScalar.val).Pairwise (· > ·))
    (space : v.val.length + (gaps u.val (ls.map UScalar.val)).length ≤ Usize.max) :
    ∃ w, collect ls u v = ok w ∧ values w = values v ++ (gaps u.val (ls.map UScalar.val)).map encode := by
  induction ls generalizing u v with
  | nil => exact ⟨v,rfl,by simp [gaps]⟩
  | cons l ls ih =>
    simp only [List.map_cons,gaps,List.length_append] at space
    obtain ⟨lower,tail⟩ := List.pairwise_cons.mp desc
    have lt : l.val < u.val := lower _ (by simp)
    obtain ⟨w,step,eq⟩ := append v u l lt (by
      intro yes
      simp [yes] at space
      omega)
    have len := congrArg List.length eq
    simp only [values,List.length_map,List.length_append] at len
    obtain ⟨out,run,done⟩ := ih l w tail (by omega)
    exact ⟨out,by simp [collect,step,run],by simp only [done,eq,List.map_cons,gaps,List.map_append,List.append_assoc]⟩

def asSlice (v : Buffer) : Slice K :=
  Slice.from v.val (by simp)

theorem complete {read : Node → Option Node} {stop : K} {x last : Node}
    (ls : List K) (done : walk read stop x = some (last,ls.map UScalar.val))
    (empty : Buffer) (init : empty.val = [])
    (space : (gaps x.generation.val (ls.map UScalar.val)).length + 1 <
      2 ^ UScalarTy.Usize.numBits) :
    ∃ w : Buffer, collect ls x.generation empty = ok w ∧
      ∀ g, history_gc.trace_contains stop x.generation (asSlice w) g =
        ok (decide (g.val ∈ ls.map UScalar.val)) := by
  obtain ⟨_,sorted,bounds,_⟩ := walk_spec read stop x last _ done
  have desc := List.pairwise_cons.mpr ⟨fun g hg => (bounds g hg).2,sorted⟩
  have room : (gaps x.generation.val (ls.map UScalar.val)).length ≤ Usize.max := by
    rw [Usize.max_def]
    rw [Usize.numBits_def]
    omega
  obtain ⟨w,run,eq⟩ := collectSpec ls x.generation empty desc (by simpa [init] using room)
  simp only [values,init,List.map_nil,List.nil_append] at eq
  have len := congrArg List.length eq
  simp only [List.length_map] at len
  refine ⟨w,run,fun g => compressed done _ g ?_ ?_⟩
  · simp [roots,asSlice,eq]
  · simpa [asSlice,len] using space

end PersistCollectionsProofKernel.HistoryGapBuffer
