import CowHistory

namespace PersistCollections.BPlusTree.Cow.Sessions

structure Frame where
  addr : Address
  page : DiskPage
  charge : Nat

abbrev Pool := List Frame

structure Limit where
  pages : Nat
  bytes : Nat

def used (p : Pool) := (p.map Frame.charge).sum

def Good (file : PageFile) (lim : Limit) (p : Pool) : Prop :=
  p.length ≤ lim.pages ∧ used p ≤ lim.bytes ∧
    ∀ f ∈ p, file[f.addr]?.join = some f.page

-- Oldest entry first. Only called after checking the item can fit alone.
def enqueue (lim : Limit) (f : Frame) : Pool → Pool
  | [] => [f]
  | x::xs =>
    if (x::xs).length < lim.pages ∧ used (x::xs) + f.charge ≤ lim.bytes
    then (x::xs) ++ [f] else enqueue lim f xs

private theorem snoc (xs : List Nat) (n : Nat) : (xs ++ [n]).sum = xs.sum + n := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.add_assoc]

theorem enqueue_good {file : PageFile} {lim : Limit} (f : Frame)
    (source : file[f.addr]?.join = some f.page)
    (capacity : 0 < lim.pages ∧ f.charge ≤ lim.bytes)
    (p : Pool) (valid : Good file lim p) : Good file lim (enqueue lim f p) := by
  induction p with
  | nil =>
    refine ⟨capacity.1,by simpa [enqueue,used] using capacity.2,?_⟩
    intro y hy
    simp [enqueue] at hy
    subst y; exact source
  | cons x xs ih =>
    obtain ⟨count,size,sound⟩ := valid
    rw [enqueue]
    split
    · rename_i fit
      refine ⟨by simp; simp at fit; omega,?_,?_⟩
      · simpa [used,snoc,Nat.add_assoc] using fit.2
      · intro y hy
        rcases List.mem_append.mp hy with h|h
        · exact sound y h
        · simp at h; subst y; exact source
    · apply ih
      refine ⟨by simp at count; omega,?_,fun y hy => sound y (by simp [hy])⟩
      simp [used] at size ⊢
      omega

structure Access where
  addr : Address
  charge : Nat
  admit : Bool

def fetch (file : PageFile) (lim : Limit) (p : Pool) (a : Access) : Pool :=
  if p.any (fun f => f.addr == a.addr) then p else
  match file[a.addr]?.join with
  | none => p
  | some page =>
    if a.admit ∧ 0 < lim.pages ∧ a.charge ≤ lim.bytes
    then enqueue lim ⟨a.addr,page,a.charge⟩ p else p

theorem fetch_good {file : PageFile} {lim : Limit} {p : Pool}
    (h : Good file lim p) (a : Access) : Good file lim (fetch file lim p a) := by
  unfold fetch
  split
  · exact h
  · split
    · exact h
    · split
      · rename_i source cap
        exact enqueue_good _ source cap.2 p h
      · exact h

def warm (file : PageFile) (lim : Limit) (reads : List Access) :=
  reads.foldl (fetch file lim) []

theorem warm_good (file : PageFile) (lim : Limit) (reads : List Access) :
    Good file lim (warm file lim reads) := by
  have go (xs : List Access) (p : Pool) (valid : Good file lim p) :
      Good file lim (xs.foldl (fetch file lim) p) := by
    induction xs generalizing p with
    | nil => exact valid
    | cons a xs ih => exact ih _ (fetch_good valid a)
  exact go reads [] (by simp [Good,used])

def readAt (file : PageFile) (p : Pool) (addr : Address) :=
  match p.find? (fun f => f.addr == addr) with
  | none => file[addr]?.join
  | some f => some f.page

theorem hit_or_miss {file : PageFile} {lim : Limit} {p : Pool}
    (h : Good file lim p) (a : Address) : readAt file p a = file[a]?.join := by
  unfold readAt
  split
  · rfl
  · rename_i f found
    have same : f.addr = a := by simpa using List.find?_some found
    rw [← same]
    exact (h.2.2 f (List.mem_of_find?_eq_some found)).symm

def cachedFile (file : PageFile) (lim : Limit) (reads : List Access) : PageFile :=
  List.ofFn fun i : Fin file.length => readAt file (warm file lim reads) i.val

theorem cachedFile_eq (file : PageFile) (lim : Limit) (reads : List Access) :
    cachedFile file lim reads = file := by
  apply List.ext_getElem
  · simp [cachedFile]
  · intro i _ hi
    simp [cachedFile,hit_or_miss (warm_good file lim reads),hi]

theorem restart_with_pool {depth : Nat} {codec : String} {s next : History} {kind : RestartKind}
    {disk : Disk} (trace : Trace depth codec (initial codec) s)
    (restart : Restart s kind disk next) (lim : Limit) (reads : List Access) :
    next.visible.AtLeast s.confirmed ∧
    reopen depth codec {disk with pages := disk.pages.map (fun f => cachedFile f lim reads)} =
      some next.visible.view := by
  simpa [cachedFile_eq] using restart_from_empty depth codec trace restart

-- Extensional finite-map semantics. A tombstone writes none.
abbrev Values := Nat → Option String
abbrev Change := Nat × Option String

def put (s : Values) (e : Change) : Values :=
  fun k => if k = e.1 then e.2 else s k

def run (s : Values) (xs : List Change) := xs.foldl put s

def lastWrites : List Change → List Change
  | [] => []
  | x::xs => if x.1 ∈ xs.map Prod.fst then lastWrites xs else x :: lastWrites xs

theorem uniqueWrites (xs : List Change) :
    (lastWrites xs).Sublist xs ∧ ((lastWrites xs).map Prod.fst).Nodup := by
  induction xs with
  | nil => simp [lastWrites]
  | cons x xs ih =>
    rw [lastWrites]
    split
    · exact ⟨ih.1.cons _,ih.2⟩
    · rename_i absent
      exact ⟨ih.1.cons₂ _, List.nodup_cons.mpr
        ⟨fun h => absent ((ih.1.map Prod.fst).subset h), ih.2⟩⟩

theorem commute (s : Values) (a b : Change) (ne : a.1 ≠ b.1) :
    put (put s a) b = put (put s b) a := by
  funext k
  by_cases h : k = a.1
  · simp [put,h,ne]
  · simp [put,h]

theorem shadowed (s : Values) (x : Change) (xs : List Change)
    (later : x.1 ∈ xs.map Prod.fst) : run (put s x) xs = run s xs := by
  induction xs generalizing s with
  | nil => simp at later
  | cons y ys ih =>
    simp only [run,List.foldl_cons]
    by_cases h : x.1 = y.1
    · have same : put (put s x) y = put s y := by
        funext k; by_cases hit : k = y.1 <;> simp [put,h,hit]
      rw [same]
    · rw [commute s x y h]
      exact ih _ (by simpa [h] using later)

theorem coalesce (s : Values) (xs : List Change) : run s (lastWrites xs) = run s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [lastWrites]
    split
    · rename_i later
      exact (ih s).trans (shadowed s x xs later).symm
    · exact ih (put s x)

theorem reorder (s : Values) {xs ys : List Change}
    (perm : xs.Perm ys) (unique : (xs.map Prod.fst).Nodup) : run s xs = run s ys := by
  induction perm generalizing s with
  | nil => rfl
  | cons x p ih => exact ih (put s x) (List.nodup_cons.mp unique).2
  | swap a b xs =>
    have ne : b.1 ≠ a.1 := by simp at unique; exact unique.1.1
    simp only [run,List.foldl_cons,commute s b a ne]
  | trans p _ left right =>
    exact (left s unique).trans (right s ((p.map Prod.fst).nodup_iff.mp unique))

def grouped (xs : List Change) :=
  (lastWrites xs).mergeSort (fun a b => decide (a.1 ≤ b.1))

theorem grouped_eq (s : Values) (xs : List Change) : run s (grouped xs) = run s xs :=
  (reorder s (List.mergeSort_perm (lastWrites xs) _).symm (uniqueWrites xs).2).symm.trans
    (coalesce s xs)

-- At every fence, equality goes to the right child. Untouched keys keep
-- their published value. This applies recursively at arbitrary depths.
theorem route (s : Values) (k : Nat) (p : Nat → Bool) (xs : List Change) :
    run s (xs.filter (fun e => p e.1 == p k)) k = run s xs k := by
  have aux (ys : List Change) (a b : Values) (eq : a k = b k) :
      run a (ys.filter (fun e => p e.1 == p k)) k = run b ys k := by
    induction ys generalizing a b with
    | nil => exact eq
    | cons y ys ih =>
      rw [List.filter_cons]
      split
      · apply ih (put a y) (put b y)
        simp [put,eq]
      · rename_i different
        have ne : k ≠ y.1 := by intro h; simp [h] at different
        apply ih a (put b y)
        simp [put,ne,eq]
  exact aux xs s s rfl

theorem grouped_fence (s : Values) (k fence : Nat) (xs : List Change) :
    run s ((grouped xs).filter (fun e => decide (e.1 < fence) == decide (k < fence))) k =
      run s xs k := by
  rw [← grouped_eq s xs]
  exact route s k (fun i => decide (i < fence)) (grouped xs)

structure Store where
  generation : Nat
  rows : Values

structure Batch where
  expected : Nat
  changes : List Change

def accepts (s : Store) (b : Batch) : Bool :=
  decide (b.expected = s.generation ∧ s.generation < maxId ∧ b.changes ≠ [])

def publish (s : Store) (b : Batch) : Store :=
  if accepts s b then ⟨s.generation + 1, run s.rows (grouped b.changes)⟩ else s

theorem conflict (s : Store) (b : Batch) (stale : b.expected ≠ s.generation) :
    publish s b = s := by simp [publish,accepts,stale]

theorem one_winner (s : Store) (a b : Batch) (win : accepts s a)
    (same : b.expected = a.expected) :
    publish (publish s a) b = publish s a ∧
      (publish s a).rows = run s.rows a.changes := by
  have ok := of_decide_eq_true win
  refine ⟨conflict _ _ ?_,by simp [publish,win,grouped_eq]⟩
  simp [publish,win,same,ok.1]

-- Only successful nonempty commits advance the serial reference history.
def serial : Store → List Batch → Store
  | s, [] => s
  | s, b::bs => if accepts s b then
      serial ⟨s.generation+1,run s.rows b.changes⟩ bs
    else serial s bs

theorem serial_equivalence (s : Store) (bs : List Batch) :
    bs.foldl publish s = serial s bs := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    cases win : accepts s b <;> simp [serial,publish,win,grouped_eq,ih]


-- Fix any one live reader. Its root can only address its captured prefix.
abbrev Arenas := Bool → PageFile

inductive Action where
  | append (dst : Bool) (pages : PageFile)
  | replace (dst : Bool) (pages : PageFile)

def advance (pin : Bool) (a : Arenas) : Action → Arenas
  | .append dst xs => fun i => if i = dst then a i ++ xs else a i
  | .replace dst xs => fun i => if dst != pin && i == dst then xs else a i

theorem prefix_preserved (pin : Bool) (a : Arenas) (image : PageFile)
    (h : ∃ tail, a pin = image ++ tail) (ops : List Action) :
    ∃ tail, ops.foldl (advance pin) a pin = image ++ tail := by
  induction ops generalizing a with
  | nil => exact h
  | cons op ops ih =>
    apply ih
    obtain ⟨tail, ht⟩ := h
    cases op with
    | append dst xs =>
      by_cases e : pin = dst
      · exact ⟨tail ++ xs, by simp [advance, ← e, ht]⟩
      · exact ⟨tail, by simp [advance, e, ht]⟩
    | replace dst xs =>
      by_cases e : pin = dst
      · subst dst; exact ⟨tail, by simp [advance, ht]⟩
      · exact ⟨tail, by simp [advance, e, ht]⟩

theorem pinned_cache (pin : Bool) (a : Arenas) (ops : List Action)
    (lim : Limit) (reads : List Access) :
    cachedFile ((ops.foldl (advance pin) a pin).take (a pin).length) lim reads = a pin := by
  obtain ⟨tail, ht⟩ := prefix_preserved pin a (a pin) ⟨[], by simp⟩ ops
  rw [cachedFile_eq, ht]
  simp

end PersistCollections.BPlusTree.Cow.Sessions
