import HistoryDirectory

namespace PersistCollectionsProofKernel.HistoryCursor
open HistoryFooter (Bytes)
open HistorySidecar (Entry Checksum Index directory selected)

structure Cursor where
  actual : Nat
  cached : Option Nat

def Valid (s : Cursor) := ∀ p ∈ s.cached, p = s.actual

def start (s : Cursor) (e : Entry) :=
  if s.cached = some e.offset then s.actual else e.offset

def advance (s : Cursor) (e : Entry) : Cursor :=
  let pos := start s e + e.len
  ⟨pos, if pos < 2^64 then some pos else none⟩

theorem position {s : Cursor} (ok : Valid s) (e : Entry) : start s e = e.offset := by
  unfold start
  split
  next h => exact (ok _ h).symm
  next => rfl

theorem preserved (s : Cursor) (e : Entry) : Valid (advance s e) := by
  unfold advance Valid
  dsimp only
  split <;> simp

-- Failed I/O can leave the actual position unspecified. Clearing the
-- cache forces an explicit seek on the next attempt.
theorem retry (pos : Nat) (e : Entry) :
    Valid ⟨pos,none⟩ ∧ start ⟨pos,none⟩ e = e.offset := by
  simp [Valid,start]

def scan (crc : Checksum) (file : Bytes) (indexAt : Nat) (s : Cursor) :
    List Entry → Option (List Bytes)
  | [] => some []
  | e::es => do
    let b ← HistorySidecar.read crc file indexAt {e with offset := start s e}
    let rest ← scan crc file indexAt (advance s e) es
    some (b::rest)

theorem equivalent (crc : Checksum) (file : Bytes) (indexAt : Nat)
    (s : Cursor) (ok : Valid s) (es : List Entry) :
    scan crc file indexAt s es = es.mapM (HistorySidecar.read crc file indexAt) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    rw [scan,position ok,ih _ (preserved s e),List.mapM_cons]
    rfl

theorem indexed (keep : Entry → Bool) (crc : Checksum) (idx : Index)
    (bs : List Bytes) (pos : Nat) :
    let es := directory crc 0 bs
    scan crc (bs.flatten ++ idx.encode es) bs.flatten.length ⟨pos,none⟩ (es.filter keep) =
      some (selected keep es bs) := by
  intro es
  rw [equivalent _ _ _ _ (by simp [Valid])]
  exact HistorySidecar.indexed keep crc idx bs

def seeks (s : Cursor) : List Entry → Nat
  | [] => 0
  | e::es => (if s.cached = some e.offset then 0 else 1) + seeks (advance s e) es

theorem bounded (s : Cursor) (es : List Entry) : seeks s es ≤ es.length := by
  induction es generalizing s with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    have h := ih (advance s e)
    rw [seeks,List.length_cons]
    split <;> omega

theorem contiguous (pos : Nat) (es : List Entry) (endPos : Nat)
    (ok : HistoryDirectory.offsets endPos pos es = true) :
    seeks ⟨pos,some pos⟩ es = 0 := by
  induction es generalizing pos with
  | nil => rfl
  | cons e es ih =>
    rw [HistoryDirectory.offsets,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨eq,_,fit⟩,tail⟩ := ok
    simp at fit
    simpa [seeks,advance,start,eq,fit] using ih _ tail

theorem first_only (s : Cursor) (e : Entry) (es : List Entry) (endPos : Nat)
    (cold : s.cached = none)
    (ok : HistoryDirectory.offsets endPos 0 (e::es) = true) :
    seeks s (e::es) = 1 := by
  rw [HistoryDirectory.offsets,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨eq,_,fit⟩,tail⟩ := ok
  have h := contiguous _ _ _ tail
  simp only [Nat.zero_add] at h fit
  simp at fit
  simp [seeks,advance,start,cold,eq,fit,h]

end PersistCollectionsProofKernel.HistoryCursor
