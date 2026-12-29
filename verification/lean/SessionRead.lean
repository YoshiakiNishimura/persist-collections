import DurableGeneration

namespace PersistCollectionsProofKernel.SessionRead

abbrev Bytes := List UInt8

-- Bytes start at the requested address and end at the committed extent.
-- Both paths use the same decoder for the four-byte length.
def record (size : Bytes → Nat) (bytes : Bytes) : Option (Bytes × Nat) :=
  let n := size (bytes.take 4)
  if 4 ≤ bytes.length ∧ 0 < n ∧ n ≤ 16777216 ∧ n + 4 ≤ bytes.length then
    some ((bytes.drop 4).take n,n + 4)
  else none

def sized (size : Bytes → Nat) (bytes : Bytes) (count : Nat) :=
  let buf := bytes.take count
  let n := size (buf.take 4)
  if 4 ≤ buf.length ∧ 0 < n ∧ n ≤ 16777216 ∧ n ≤ buf.length - 4 then
    some ((buf.drop 4).take n,n + 4)
  else record size bytes

theorem anyWindow (size : Bytes → Nat) (bytes : Bytes) (count : Nat) :
    sized size bytes count = record size bytes := by
  unfold sized
  dsimp only
  split
  next h =>
    rw [List.length_take] at h
    have four : 4 ≤ count := by omega
    rw [List.take_take,Nat.min_eq_left four] at h ⊢
    have good : 4 ≤ bytes.length ∧ 0 < size (bytes.take 4) ∧
        size (bytes.take 4) ≤ 16777216 ∧ size (bytes.take 4) + 4 ≤ bytes.length := by omega
    unfold record
    dsimp only
    rw [ite_eq_left good,List.drop_take,List.take_take,Nat.min_eq_left (by omega)]
  next => rfl

theorem boundedWindow (size : Bytes → Nat) (bytes : Bytes) (count : Nat)
    (_bound : count ≤ 16384) :
    sized size bytes count = record size bytes := anyWindow _ _ _

-- Arbitrary read-ahead capacity, including short reads and oversized records.
theorem anyOffsetWindow (size : Bytes → Nat) (bytes : Bytes) (n offset : Nat) :
    (bytes.take n).drop offset = (bytes.drop offset).take (n - offset) ∧
    sized size (bytes.drop offset) (n - offset) = record size (bytes.drop offset) :=
  ⟨List.drop_take .., anyWindow _ _ _⟩

-- Both buffers are slices of the same pinned file. Their origins
-- and short-read lengths can differ even at the same requested address.
theorem dualWindow (size : Bytes → Nat) (file : Bytes)
    (address a b n m : Nat) (ha : a ≤ address) (hb : b ≤ address) :
    sized size ((file.drop a).drop (address - a)) (n - (address - a)) =
    sized size ((file.drop b).drop (address - b)) (m - (address - b)) := by
  rw [anyWindow, anyWindow, List.drop_drop, List.drop_drop,
      Nat.add_sub_of_le ha, Nat.add_sub_of_le hb]

-- For a fixed traversal, the choice of the initial short read versus
-- the secondary buffer may vary at each step without changing any record.
theorem deferredTrace (size : Bytes → Nat) (file : Bytes)
    (steps : List (Nat × Bool × Nat)) :
    (steps.map fun s => sized size (file.drop s.1) (if s.2.1 then s.2.2 else 512)) =
    steps.map (fun s => record size (file.drop s.1)) := by
  apply List.map_congr_left
  intro s _
  exact anyWindow _ _ _

theorem equivalent (size : Bytes → Nat) (bytes : Bytes) (count : Nat)
    (bound : count ≤ 512) :
    sized size bytes count = record size bytes :=
  boundedWindow size bytes count (by omega)

-- The remaining prefix of an earlier read begins at the requested record.
theorem offsetWindow (size : Bytes → Nat) (bytes : Bytes) (n offset : Nat)
    (bound : n ≤ 16384) :
    (bytes.take n).drop offset = (bytes.drop offset).take (n - offset) ∧
    sized size (bytes.drop offset) (n - offset) = record size (bytes.drop offset) :=
  ⟨List.drop_take .., boundedWindow _ _ _ (by omega)⟩

theorem prefixCharge {α : Type} (size : Bytes → Nat) (bytes : Bytes)
    (decode : Bytes → Option α) (first second : Nat) :
    (sized size bytes first).bind (fun p => (decode p.1).map (fun page => (page,p.2))) =
    (sized size bytes second).bind (fun p => (decode p.1).map (fun page => (page,p.2))) := by
  rw [anyWindow,anyWindow]

theorem cacheHit {α : Type} (size : Bytes → Nat) (bytes : Bytes)
    (decode : Bytes → Option α) (first second : Nat)
    (small : first ≤ 512) (again : second ≤ 512) :
    (sized size bytes first).bind (fun p => (decode p.1).map (fun page => (page,p.2))) =
    (sized size bytes second).bind (fun p => (decode p.1).map (fun page => (page,p.2))) := by
  rw [equivalent _ _ _ small,equivalent _ _ _ again]

-- A successful positional suffix read sees the same pinned bytes.
theorem suffixRead (bytes : Bytes) (n count : Nat)
    (header : 4 ≤ count) (partialRead : count ≤ n + 4) :
    (bytes.take count).drop 4 ++ (bytes.drop count).take (n - (count - 4)) =
      (bytes.drop 4).take n := by
  rw [List.drop_take]
  have d : bytes.drop count = (bytes.drop 4).drop (count - 4) := by
    rw [List.drop_drop, show 4 + (count - 4) = count by omega]
  rw [d, ← List.take_add, show count - 4 + (n - (count - 4)) = n by omega]

-- Saturating doubling on a machine with largest representable size m.
def nextWidth (cap prior m : Nat) (tail : Bool) : Nat :=
  let initial := min cap 4096
  if tail then min cap (max initial (min m (2 * prior))) else initial

theorem adaptiveWindow (size : Bytes → Nat) (bytes : Bytes)
    (cap prior m n : Nat) (tail : Bool) (fits : cap ≤ m)
    (short : n ≤ nextWidth cap prior m tail) :
    n ≤ cap ∧ nextWidth cap prior m tail = nextWidth cap prior (2 * prior) tail ∧
      sized size bytes n = sized size bytes cap := by
  refine ⟨?_, ?_, by rw [anyWindow, anyWindow]⟩
  · cases tail <;> simp [nextWidth] at short <;> omega
  · cases tail <;> simp [nextWidth] <;> omega

-- The old read begins at bytes[0]. The new read starts at the end of
-- its valid prefix. A short suffix contributes only its actual length.
theorem carryTail (bytes : Bytes) (offset valid fresh : Nat) (inside : offset ≤ valid) :
    (bytes.take valid).drop offset ++ (bytes.drop valid).take fresh =
      (bytes.drop offset).take (valid - offset + fresh) := by
  rw [List.drop_take, List.take_add, List.drop_drop, Nat.add_sub_of_le inside]

-- A refill which actually requests bytes has not truncated the retained tail.
theorem boundedCarry (bytes : Bytes) (offset valid count fresh : Nat)
    (inside : offset ≤ valid) (refill : min (valid - offset) count < count)
    (short : fresh ≤ count - min (valid - offset) count) :
    let kept := min (valid - offset) count
    kept + fresh ≤ count ∧
    ((bytes.take valid).drop offset).take kept ++ (bytes.drop valid).take fresh =
      (bytes.drop offset).take (kept + fresh) := by
  have eq : min (valid - offset) count = valid - offset := by omega
  dsimp only
  rw [eq]
  refine ⟨by omega, ?_⟩
  rw [List.take_of_length_le (by simp only [List.length_drop, List.length_take]; omega)]
  exact carryTail bytes offset valid fresh inside

-- Advice is issued only for a full read with a nonempty successor.
-- It does not supply any bytes to the decoder.
theorem hintBound (address n stop : Nat) (read : address + n ≤ stop)
    (positive : 0 < min (stop - (address + n)) n) :
    let next := address + n
    let len := min (stop - next) n
    next < next + len ∧ next + len ≤ stop ∧ len ≤ n := by
  dsimp
  omega

-- Ancestors with no right sibling contribute no upper bound.
def tighten (bounds : List Nat) (endKey : Nat) : Nat :=
  bounds.foldl min endKey

theorem upperFences (bounds : List Nat) (k endKey : Nat) :
    k < tighten bounds endKey ↔ k < endKey ∧ ∀ b ∈ bounds, k < b := by
  induction bounds generalizing endKey with
  | nil => simp [tighten]
  | cons b bs ih =>
    change k < tighten bs (min endKey b) ↔ _
    rw [ih]
    simp [and_assoc]

-- endKey may be one beyond the finite key universe for an unbounded leaf.
theorem localResume {V : Type} (root leaf : Nat → Option V)
    (bounds : List Nat) (lo endKey k : Nat)
    (route : ∀ x, lo ≤ x → x < endKey → (∀ b ∈ bounds, x < b) → leaf x = root x) :
    (if lo ≤ k ∧ k < tighten bounds endKey then leaf k else root k) = root k := by
  split
  · rename_i h
    obtain ⟨h₁,h₂⟩ := (upperFences bounds k endKey).mp h.2
    exact route k h.1 h₁ h₂
  · rfl

-- A refill can be shorter at the published end. Advice is optional
-- and cannot contribute bytes to the current record.
theorem streamWindow (size : Bytes → Nat) (bytes : Bytes)
    (cap prior m address stop n : Nat) (tail : Bool) (fits : cap ≤ m)
    (read : address + n ≤ stop) (short : n ≤ nextWidth cap prior m tail) :
    sized size bytes n = sized size bytes cap ∧
    (nextWidth cap prior m tail = cap →
      let len := min (stop - (address + n)) n
      len = 0 ∨ (address + n + len ≤ stop ∧ len ≤ cap)) := by
  obtain ⟨bound, _, same⟩ := adaptiveWindow size bytes cap prior m n tail fits short
  refine ⟨same, ?_⟩
  intro _
  dsimp
  omega

-- Reset leaves no visible bytes. A later short refill exposes only
-- its returned prefix, independently of which file supplied the suffix.
theorem reusePrefix (size : Bytes → Nat) (old fresh : Bytes) (n : Nat) :
    old.take 0 = [] ∧
    let storage := fresh.take n ++ old.drop (fresh.take n).length
    storage.take (fresh.take n).length = fresh.take n ∧
      sized size fresh (fresh.take n).length = record size fresh := by
  refine ⟨rfl, ?_⟩
  dsimp only
  exact ⟨by simp, anyWindow size fresh _⟩

-- Custom starts saturate at the reservation. The choice of width
-- affects the speculative read only, never the fallback record.
theorem customWidth (size : Bytes → Nat) (bytes : Bytes)
    (start cap prior m : Nat) (tail : Bool) (fits : cap ≤ m) :
    let initial := min (max start 4) cap
    let width := if tail then min cap (max initial (min m (2 * prior))) else initial
    min 4 cap ≤ width ∧ width ≤ cap ∧
      width = (if tail then min cap (max initial (2 * prior)) else initial) ∧
      sized size bytes width = record size bytes := by
  intro initial width
  refine ⟨?_, ?_, ?_, anyWindow size bytes width⟩ <;>
    unfold width initial <;> split <;> omega

-- Independent secondary budgets, including zero (direct fallback).
theorem secondaryWidths (size : Bytes → Nat) (bytes : Bytes)
    (remaining a b : Nat) :
    sized size bytes (min remaining a) = sized size bytes (min remaining b) := by
  rw [anyWindow, anyWindow]

-- The observer may include header, exact decoding, and fence checks.
theorem pageSlice {α : Type} (observe : Bytes → α) (size : Bytes → Nat)
    (bytes : Bytes) (count : Nat) :
    (sized size bytes count).map (fun p => observe p.1) =
      (record size bytes).map (fun p => observe (p.1.map id)) := by
  simp [anyWindow]

-- Rounding a full window down must leave room beyond the prefix.
theorem alignedEnd (size : Bytes → Nat) (bytes : Bytes) (addr count kept : Nat)
    (large : 65536 ≤ count) (room : kept < count) :
    let cut := count - (addr + count) % 4096
    let n := if kept < cut then cut else count
    kept < n ∧ n ≤ count ∧ count - n < 4096 ∧
    (n = count ∨ (addr + n) % 4096 = 0) ∧
    sized size bytes n = sized size bytes count := by
  intro cut n
  rw [anyWindow, anyWindow]
  have eq : addr + cut = 4096 * ((addr + count) / 4096) := by unfold cut; omega
  have aligned : (addr + cut) % 4096 = 0 := by rw [eq]; simp
  unfold n
  split
  · exact ⟨by assumption, by unfold cut; omega, by unfold cut; omega, Or.inr aligned, rfl⟩
  · exact ⟨room, Nat.le_refl _, by omega, Or.inl rfl, rfl⟩

-- Every row in a sorted nonempty leaf lies between its endpoints.
theorem coveredLeaf {V : Type} (lo hi : Nat) (a : Nat × V) (xs : List (Nat × V))
    (sorted : (a :: xs).Pairwise (fun x y => x.1 < y.1))
    (low : lo ≤ a.1) (high : ((a :: xs).getLast (by simp)).1 ≤ hi) :
    (a :: xs).filter (fun p => decide (lo ≤ p.1 ∧ p.1 ≤ hi)) = a :: xs := by
  apply List.filter_eq_self.mpr
  intro p hp
  simp only [decide_eq_true_eq]
  induction xs generalizing a p with
  | nil =>
    simp at hp
    subst p
    exact ⟨low,high⟩
  | cons b xs ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp sorted
    have ab := head b (by simp)
    have next := ih b tail (Nat.le_trans low (Nat.le_of_lt ab)) high
    rcases List.mem_cons.mp hp with rfl | mem
    · exact ⟨low, Nat.le_trans (Nat.le_of_lt ab) (next b (by simp)).2⟩
    · exact next p mem

-- A trace can choose a different initial buffer for each request.
theorem mixedWidths (size : Bytes → Nat) (requests : List (Bytes × Nat))
    (choose : Nat → Nat) :
    requests.map (fun r => sized size r.1 (choose r.2)) =
      requests.map (fun r => record size r.1) := by
  apply List.map_congr_left
  intro r _
  exact anyWindow size r.1 (choose r.2)

end PersistCollectionsProofKernel.SessionRead

namespace PersistCollectionsProofKernel.SessionRead

-- Bytes remaining in the pinned prefix are given by bytes.length.
def pagePrefix (address remaining capacity unit : Nat) :=
  min (min capacity remaining) (max 4 (unit - address % unit))

theorem pagePrefixBound (address remaining capacity unit : Nat)
    (stack : 4 ≤ capacity) :
    let n := pagePrefix address remaining capacity unit
    n ≤ capacity ∧ n ≤ remaining ∧ min 4 remaining ≤ n ∧
      (4 ≤ unit - address % unit → n ≤ unit - address % unit) := by
  unfold pagePrefix
  dsimp
  omega

-- Short successful reads may return less than the requested prefix.
theorem pagePrefixExact {α : Type} (size : Bytes → Nat) (bytes : Bytes)
    (decode : Bytes → Option α) (address capacity unit actual : Nat)
    (stack : 4 ≤ capacity)
    (short : actual ≤ pagePrefix address bytes.length capacity unit) :
    actual ≤ bytes.length ∧
    (sized size bytes actual).bind (fun p => (decode p.1).map (fun page => (page,p.2))) =
    (sized size bytes 512).bind (fun p => (decode p.1).map (fun page => (page,p.2))) :=
  ⟨Nat.le_trans short (pagePrefixBound address bytes.length capacity unit stack).2.1,
    prefixCharge size bytes decode actual 512⟩

end PersistCollectionsProofKernel.SessionRead

namespace PersistCollectionsProofKernel.SessionRead

-- Conditional on the same parsed sequence length and one raw byte per u8.
-- Return the unused suffix so the result also covers a value inside a leaf.
def byteSequence : Nat → Bytes → Option (Bytes × Bytes)
  | 0, xs => some ([], xs)
  | _ + 1, [] => none
  | n + 1, x :: xs => (byteSequence n xs).map fun p => (x :: p.1, p.2)

def bulkBytes (n : Nat) (xs : Bytes) : Option (Bytes × Bytes) :=
  if n ≤ xs.length then some (xs.take n, xs.drop n) else none

theorem bulkEquivalent (n : Nat) (xs : Bytes) :
    byteSequence n xs = bulkBytes n xs := by
  induction n generalizing xs with
  | zero => simp [byteSequence, bulkBytes]
  | succ n ih =>
    cases xs with
    | nil => simp [byteSequence, bulkBytes]
    | cons x xs =>
      simp only [byteSequence, ih, bulkBytes, List.length_cons, Nat.succ_le_succ_iff]
      split <;> simp

theorem bulkFrame (value suffix : Bytes) :
    byteSequence value.length (value ++ suffix) = some (value, suffix) := by
  simp [bulkEquivalent, bulkBytes]

end PersistCollectionsProofKernel.SessionRead

namespace PersistCollectionsProofKernel.SessionRead

-- After shared validation, routing depends only on keys. A selector may
-- report a miss or an index. Materializing only the chosen bytes preserves
-- the answer even for a miss or an out-of-bounds index.
theorem copySelected {K V W : Type} (rows : List (K × V)) (own : V → W)
    (choose : List K → Option Nat) :
    let owned := rows.map fun p => (p.1, own p.2)
    (choose (owned.map Prod.fst)).bind (fun i => owned[i]?.map Prod.snd) =
    (choose (rows.map Prod.fst)).bind (fun i => rows[i]?.map (fun p => own p.2)) := by
  simp [List.map_map, Function.comp_def, List.getElem?_map, Option.map_map]

end PersistCollectionsProofKernel.SessionRead

namespace PersistCollectionsProofKernel.SessionRead

-- Mapping ends at the published length even when another writer appends.
-- This equality includes malformed frames and all initial read window sizes.
theorem mappedPinned (size : Bytes → Nat) (published tail : Bytes) (offset window : Nat) :
    record size (((published ++ tail).take published.length).drop offset) =
      sized size (published.drop offset) window := by
  simp [anyWindow]

end PersistCollectionsProofKernel.SessionRead

namespace PersistCollectionsProofKernel.SessionRead.Results

-- One immutable snapshot. None at the outer level is a cache miss;
-- some none is a cached negative lookup. A slot can be shared by any readers.
abbrev Store (K V : Type) := Nat → K → Option (Option V)
structure State (K V : Type) where
  slots : Store K V
  route : Nat → Option Nat

variable {K V : Type} [DecidableEq K] (source : K → Option V)
def Valid (s : State K V) : Prop :=
  ∀ i k v, s.slots i k = some v → v = source k

def answer (s : State K V) (reader : Nat) (k : K) : Option V :=
  ((s.route reader).bind fun i => s.slots i k).getD (source k)

inductive Event (K : Type) where
  | switch (reader : Nat) (target : Option Nat)
  | fill (slot : Nat) (k : K)
  | discard (keep : Nat → K → Bool)
  | idle

def step (s : State K V) : Event K → State K V
  | .switch r t => {s with route := fun j => if j = r then t else s.route j}
  | .fill i k => {s with slots := fun j q =>
      if j = i ∧ q = k then some (source k) else s.slots j q}
  | .discard keep => {s with slots := fun j q => if keep j q then s.slots j q else none}
  | .idle => s

theorem preserve (s : State K V) (h : Valid source s) (e : Event K) :
    Valid source (step source s e) := by
  cases e with
  | switch | idle => exact h
  | fill i k =>
    intro j q v hv
    simp only [step] at hv
    split at hv
    · rename_i eq
      rw [eq.2]
      exact (Option.some.inj hv).symm
    · exact h j q v hv
  | discard keep =>
    intro j q v hv
    simp only [step] at hv
    split at hv
    · exact h j q v hv
    · contradiction

theorem arbitraryTrace (events : List (Event K)) (route : Nat → Option Nat)
    (reader : Nat) (key : K) :
    let final := events.foldl (step source) ⟨fun _ _ => none, route⟩
    Valid source final ∧ answer source final reader key = source key := by
  have all (es : List (Event K)) (s : State K V) (h : Valid source s) :
      Valid source (es.foldl (step source) s) := by
    induction es generalizing s with
    | nil => exact h
    | cons e es ih => exact ih _ (preserve source s h e)
  intro final
  have ok : Valid source final := all events _ (by intro i k v; simp)
  refine ⟨ok, ?_⟩
  unfold answer
  cases final.route reader with
  | none => rfl
  | some i =>
    change (final.slots i key).getD (source key) = source key
    cases hx : final.slots i key with
    | none => rfl
    | some v => exact ok i key v hx

end PersistCollectionsProofKernel.SessionRead.Results

namespace PersistCollectionsProofKernel.SessionRead

theorem hintExtent (address published unit : Nat) (hu : 0 < unit) :
    let n := min (published - address) (unit - address % unit)
    (0 < n ↔ address < published) ∧
    (0 < n → address + n ≤ published ∧ address % unit + n ≤ unit) := by
  have := Nat.mod_lt address hu
  dsimp
  omega

-- Hint effects can change arbitrary OS residency state. Logical reads
-- remain functions of the pinned snapshot. Windows may contain duplicates.
def hinted {S K V : Type} (advise : S → List K → S) (lookup : K → Option V)
    (state : S) : List (List K) → S × List (Option V)
  | [] => (state, [])
  | chunk :: rest =>
    let tail := hinted advise lookup (advise state chunk) rest
    (tail.1, chunk.map lookup ++ tail.2)

theorem hintOrder {S K V : Type} (advise : S → List K → S) (lookup : K → Option V)
    (state : S) (chunks : List (List K)) :
    (hinted advise lookup state chunks).2 = chunks.flatten.map lookup := by
  induction chunks generalizing state with
  | nil => rfl
  | cons chunk rest ih => simp [hinted, ih]

end PersistCollectionsProofKernel.SessionRead

namespace PersistCollectionsProofKernel.SessionRead

-- Timing, controller proposals and OS faults are all permitted to affect
-- the next decision, even on probe batches. The two plans may start with
-- unrelated state types and partition a request differently.
theorem adaptiveHintEquivalent {A B K V : Type}
    (nextA : A → List K → A) (nextB : B → List K → B)
    (a : A) (b : B) (lookup : K → Option V)
    (left right : List (List K)) (same : left.flatten = right.flatten) :
    (hinted nextA lookup a left).2 = (hinted nextB lookup b right).2 := by
  rw [hintOrder, hintOrder, same]

end PersistCollectionsProofKernel.SessionRead

namespace PersistCollectionsProofKernel.SessionRead

-- Buffered builders can have an arbitrary partially flushed suffix.
-- Both a short first read and a full window see only the committed prefix.
theorem checkpointPositioned (size : Bytes → Nat) (committed tail : Bytes)
    (address count : Nat) :
    sized size (((committed ++ tail).take committed.length).drop address)
      (max 4 count) = record size (committed.drop address) := by
  simp [anyWindow]

-- After consuming the header, only the missing payload bytes are fetched.
theorem checkpointSuffix (payload : Bytes) (haveBytes : Nat) :
    payload.take haveBytes ++ payload.drop haveBytes = payload :=
  List.take_append_drop ..

end PersistCollectionsProofKernel.SessionRead

namespace PersistCollectionsProofKernel.SessionRead

-- Suggest the first window, then its successor before reading the current
-- window. Advice may reorder, discard or coalesce speculative requests.
def ahead {S K V : Type} (suggest : S → List K → S) (lookup : K → Option V)
    (state : S) : List (List K) → S × List (Option V)
  | [] => (state, [])
  | chunk :: rest =>
    let next := match rest.head? with
      | none => state
      | some keys => suggest state keys
    let tail := ahead suggest lookup next rest
    (tail.1, chunk.map lookup ++ tail.2)

theorem aheadOrder {S K V : Type} (suggest : S → List K → S) (lookup : K → Option V)
    (state : S) (chunks : List (List K)) :
    (ahead suggest lookup state chunks).2 = chunks.flatten.map lookup := by
  induction chunks generalizing state with
  | nil => rfl
  | cons chunk rest ih => simp [ahead, ih]

def windows {K : Type} (w : Nat) (hw : 0 < w) (xs : List K) : List (List K) :=
  if xs.isEmpty then [] else xs.take w :: windows w hw (xs.drop w)
termination_by xs.length
decreasing_by
  simp_all
  have : 0 < xs.length := List.length_pos_of_ne_nil (by assumption)
  omega

theorem flattenWindows {K : Type} (w : Nat) (hw : 0 < w) (xs : List K) :
    (windows w hw xs).flatten = xs := by
  induction xs using windows.induct w hw with
  | case1 xs h => simp_all [windows]
  | case2 xs h ih => rw [windows, ite_eq_right h, List.flatten_cons, ih, List.take_append_drop]

theorem aheadBatch {S K V : Type} (suggest : S → List K → S) (lookup : K → Option V)
    (state : S) (xs : List K) (w : Nat) (hw : 0 < w) :
    let chunks := windows w hw xs
    let initial := match chunks.head? with
      | none => state
      | some keys => suggest state keys
    (ahead suggest lookup initial chunks).2 = xs.map lookup := by
  dsimp only
  rw [aheadOrder, flattenWindows w hw]

end PersistCollectionsProofKernel.SessionRead
