import IndexMaintenance

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.IndexRecovery
open PersistCollections IndexMaintenance
abbrev Op := PersistCollections.Change

/-- The decoder classifies an incomplete final header or payload as torn.
    Complete malformed frames (including checksum failures) are invalid. -/
inductive Frame where
  | complete (seq : Nat) (op : Op)
  | torn
  | invalid

/-- Only the contiguous suffix newer than the published checkpoint is replayed.
    Old log frames may survive a crash between publication and truncation. -/
def accepted (seq : Nat) (previous : Option Nat) : List Frame → Option (List Op)
  | [] => some []
  | .torn :: _ => some []
  | .invalid :: _ => none
  | .complete n op :: rest =>
    if n = 0 ∨ previous.any (fun k => k+1 != n) then none
    else if n ≤ seq then accepted seq (some n) rest
    else if n = seq+1 then (accepted n (some n) rest).map (op :: ·)
    else none

theorem gap_rejected (seq n : Nat) (op : Op) (rest : List Frame) (h : seq+1 < n) :
    accepted seq none (.complete n op :: rest) = none := by
  simp [accepted, show n ≠ 0 by omega, show ¬ n ≤ seq by omega, show n ≠ seq+1 by omega]

theorem torn_tail (seq : Nat) (prev : Option Nat) (frames : List Frame) :
    accepted seq prev (frames ++ [.torn]) = accepted seq prev frames := by
  induction frames generalizing seq prev with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [accepted, ih]

/-- Complete frames produced from borrowed requests, before ownership transfer. -/
def queuedFrames {α : Type} (encode : α → Op) (seq : Nat) : List α → List Frame
  | [] => []
  | r :: rs => .complete (seq+1) (encode r) :: queuedFrames encode (seq+1) rs

theorem queued_prefix {α : Type} (encode transfer : α → Op)
    (same : ∀ r, encode r = transfer r) (seq : Nat) (rs : List α)
    (prev : Option Nat) (adjacent : prev = none ∨ prev = some seq) :
    accepted seq prev (queuedFrames encode seq rs ++ [.torn]) =
      some (rs.map transfer) := by
  rw [torn_tail]
  induction rs generalizing seq prev with
  | nil => rfl
  | cons r rs ih =>
    have tail := ih (seq+1) (some (seq+1)) (.inr rfl)
    rcases adjacent with rfl | rfl <;>
      simp [queuedFrames, accepted, tail, same]

def primary (s : State) : List Op → Option State
  | [] => some s
  | op :: rest => (PersistCollections.apply s op).bind (fun next => primary next rest)

def delta (s : State) (c : Cache) : List Op → Option (State × Cache)
  | [] => some (s,c)
  | op :: rest => (PersistCollections.apply s op).bind fun next =>
    delta next (update next.rows c (touched op) .immediate) rest

def canonical (s : State) := (s, rebuild s.rows)

theorem delta_correct (s : State) (ops : List Op) :
    delta s (rebuild s.rows) ops = (primary s ops).map canonical := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih =>
    cases ok : PersistCollections.apply s op with
    | none => simp [delta,primary,ok]
    | some next =>
      have clean : update next.rows (rebuild s.rows) (touched op) .immediate =
          rebuild next.rows := by
        simp only [update, rebuild, Cache.mk.injEq, and_true]
        funext i
        split
        · rfl
        next ne => exact apply_local ok i ne
      simp [delta,primary,ok,clean,ih]

inductive Policy where
  | saved | rebuildAll | walDelta

/-- Missing or undecodable images are none. For readable images model the
    full relation check, even when a foreign image has the same sequence. -/
noncomputable def validated (rows : List Row) (image : Option Postings) : Cache := by
  classical
  exact match image with
    | some idx => if idx = snapshot rows then ⟨idx,[]⟩ else rebuild rows
    | none => rebuild rows

theorem validated_eq (rows : List Row) (image : Option Postings) :
    validated rows image = rebuild rows := by
  cases image with
  | none => rfl
  | some idx =>
    unfold validated
    split <;> simp_all [rebuild]

noncomputable def recover (s : State) (seq : Nat) (frames : List Frame)
    (policy : Policy) (image : Option Postings) :=
  (accepted seq none frames).bind fun ops =>
    match policy with
    | .saved => (primary s ops).map fun r => (r,validated r.rows image)
    | .rebuildAll => (primary s ops).map canonical
    | .walDelta => delta s (validated s.rows image) ops

theorem crash_recovery (s : State) (seq : Nat) (frames : List Frame)
    (policy : Policy) (image : Option Postings) :
    recover s seq frames policy image =
      ((accepted seq none frames).bind (primary s)).map canonical := by
  cases h : accepted seq none frames <;> cases policy <;>
    simp [recover,h,validated_eq,delta_correct]
  rfl

theorem primary_append (s : State) (before after : List Op) :
    primary s (before ++ after) = (primary s before).bind (fun mid => primary mid after) := by
  induction before generalizing s with
  | nil => rfl
  | cons op rest ih =>
    cases step : PersistCollections.apply s op <;> simp [primary,step,ih]

/-- Moving the accepted prefix into a durable checkpoint leaves the same result
    on either side of publication, even with different index images. -/
theorem checkpoint_switch {s mid : State} {seq seq' : Nat} {old new : List Frame}
    {before after : List Op}
    (oldLog : accepted seq none old = some (before ++ after))
    (published : primary s before = some mid)
    (newLog : accepted seq' none new = some after)
    (a b : Policy) (x y : Option Postings) :
    recover s seq old a x = recover mid seq' new b y := by
  rw [crash_recovery, crash_recovery, oldLog,newLog]
  simp [primary_append,published]

theorem crash_in_frame (s : State) (seq : Nat) (frames : List Frame)
    (a b : Policy) (x y : Option Postings) :
    recover s seq (frames ++ [.torn]) a x = recover s seq frames b y := by
  rw [crash_recovery, crash_recovery, torn_tail]

theorem primary_valid {s live : State} (ops : List Op) (valid : s.Valid)
    (ok : primary s ops = some live) : live.Valid := by
  induction ops generalizing s with
  | nil => simp [primary] at ok; exact ok ▸ valid
  | cons op rest ih =>
    cases step : PersistCollections.apply s op with
    | none => simp [primary,step] at ok
    | some next =>
      exact ih (apply_preserves_valid s next op valid step) (by simpa [primary,step] using ok)

theorem recovered_bounds {s live : State} {seq : Nat} {frames : List Frame}
    (valid : s.Valid) (ok : (accepted seq none frames).bind (primary s) = some live) :
    ∀ r ∈ live.rows, r.id ≤ maxId := by
  cases read : accepted seq none frames with
  | none => simp [read] at ok
  | some ops =>
    have h := primary_valid (live := live) ops valid (by simpa [read] using ok)
    exact fun r mem => Nat.le_trans (Nat.le_of_lt (h.2.2.2 r mem).2) h.2.1

theorem restrict_after_crash {s live : State} {seq : Nat} {frames : List Frame}
    (ok : (accepted seq none frames).bind (primary s) = some live)
    (valid : s.Valid)
    (p : Predicate) (policy : Policy) (image : Option Postings) (path : HashLookup.Path) :
    ∃ cache, recover s seq frames policy image = some (live, cache) ∧
      IndexMaintenance.run p (recovered_bounds valid ok) cache path = restrict live.rows p := by
  rw [crash_recovery,ok]
  exact ⟨rebuild live.rows,rfl,IndexMaintenance.correct p (recovered_bounds valid ok) (.start _) path⟩

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.IndexRecovery
