import HistoryWords

namespace PersistCollectionsProofKernel.HistoryFrames
open HistoryFooter (Bytes)
open HistoryWords (encode decode width inverse restore)

def frame (payload : Bytes) := encode 8 payload.length ++ payload
def pack (rows : List Bytes) := rows.flatMap frame

-- The limit is the maximum representable usize. A zero-length record
-- still consumes its eight-byte length field before payload decoding.
def parse (limit : Nat) (bs : Bytes) : Option (List Bytes) :=
  if bs = [] then some []
  else if 8 ≤ bs.length then
    let n := decode (bs.take 8)
    let body := bs.drop 8
    if n ≤ limit ∧ n ≤ body.length then
      (parse limit (body.drop n)).map (fun tail => body.take n :: tail)
    else none
  else none
termination_by bs.length
decreasing_by simp; omega

theorem roundtrip (limit : Nat) (rows : List Bytes)
    (fit : ∀ r ∈ rows, r.length ≤ limit ∧ r.length < 256^8) :
    parse limit (pack rows) = some rows := by
  induction rows with
  | nil => rw [parse]; simp [pack]
  | cons r rs ih =>
    obtain ⟨small,bound⟩ := fit r (by simp)
    have tail := ih (fun x hx => fit x (by simp [hx]))
    have eq : pack (r::rs) = encode 8 r.length ++ (r ++ pack rs) := by
      simp [pack,frame]
    have size : 8 ≤ (pack (r::rs)).length := by rw [eq]; simp [width]
    have header : (pack (r::rs)).take 8 = encode 8 r.length := by
      rw [eq]; simpa only [width] using List.take_left (l₁ := encode 8 r.length) (l₂ := r ++ pack rs)
    have body : (pack (r::rs)).drop 8 = r ++ pack rs := by
      rw [eq]; simpa only [width] using List.drop_left (l₁ := encode 8 r.length) (l₂ := r ++ pack rs)
    have ne : pack (r::rs) ≠ [] := by intro h; simp [h] at size
    rw [parse,ite_eq_right ne,ite_eq_left size]
    simp only [header,body,inverse _ _ bound,List.drop_left,List.take_left,tail]
    simp [small]

theorem exact {limit : Nat} (bs : Bytes) (rows : List Bytes)
    (ok : parse limit bs = some rows) :
    pack rows = bs ∧ ∀ r ∈ rows, r.length ≤ limit ∧ r.length < 256^8 := by
  rw [parse] at ok
  split at ok
  next empty =>
    subst bs; simp at ok; subst rows; simp [pack]
  next nonempty =>
    split at ok
    next len =>
      dsimp only at ok
      split at ok
      next fits =>
        obtain ⟨tail,done,eq⟩ := Option.map_eq_some_iff.mp ok
        subst rows
        obtain ⟨packed,small⟩ := exact ((bs.drop 8).drop (decode (bs.take 8))) tail done
        have headLen : (bs.take 8).length = 8 := by simp [len]
        have size : ((bs.drop 8).take (decode (bs.take 8))).length = decode (bs.take 8) :=
          List.length_take_of_le fits.2
        have headEq := restore (bs.take 8)
        rw [headLen] at headEq
        constructor
        · unfold pack at *
          rw [List.flatMap_cons,packed,frame,size,headEq,List.append_assoc,
            List.take_append_drop,List.take_append_drop]
        · intro r hr
          rcases List.mem_cons.mp hr with rfl | mem
          · rw [size]
            exact ⟨fits.1,by simpa only [headLen] using HistoryWords.bound (bs.take 8)⟩
          · exact small r mem
      next => contradiction
    next => contradiction
termination_by bs.length
decreasing_by simp; omega

end PersistCollectionsProofKernel.HistoryFrames
