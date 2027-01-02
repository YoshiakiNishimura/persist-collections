import CowHistory

private theorem natSumAppend (a b : List Nat) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]
attribute [local simp] natSumAppend

private theorem divMonotone {a b k : Nat} (h : a ≤ b) : a / k ≤ b / k := by
  by_cases hk : k = 0
  · simp [hk]
  exact (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hk)).mpr
    (Nat.le_trans (Nat.div_mul_le_self a k) h)

private theorem takeAcross {α : Type} (a b : List α) (n : Nat) :
    (a ++ b).take n = a.take n ++ b.take (n - a.length) := by
  induction a generalizing n with
  | nil => simp
  | cons x xs ih =>
    cases n with
    | zero => simp
    | succ n => simp [ih]

namespace PersistCollections.BPlusTree.Cow.Sessions
-- Leaf keys are ordered. A hit stays at the front for repeated probes.
def seekRows {V : Type} (k : Nat) (rows : List (Nat × V)) :=
  rows.dropWhile (fun p => decide (p.1 < k))

def firstValue {V : Type} (k : Nat) (rows : List (Nat × V)) : Option V :=
  rows.head?.bind (fun p => if p.1 = k then some p.2 else none)

def cursorRows {V : Type} : List Nat → List (Nat × V) → List (Option V)
  | [], _ => []
  | k :: ks, rows =>
    let rest := seekRows k rows
    firstValue k rest :: cursorRows ks rest

theorem seekAgain {V : Type} (a b : Nat) (le : a ≤ b) (rows : List (Nat × V)) :
    seekRows b (seekRows a rows) = seekRows b rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    by_cases h : r.1 < a
    · have hb := Nat.lt_of_lt_of_le h le
      simpa [seekRows, List.dropWhile_cons, h, hb] using ih
    · simp [seekRows, List.dropWhile_cons, h]

theorem cursorExact {V : Type} (ks : List Nat) (ordered : ks.Pairwise (· ≤ ·))
    (rows : List (Nat × V)) :
    cursorRows ks rows = ks.map (fun k => firstValue k (seekRows k rows)) := by
  induction ks generalizing rows with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨le, tail⟩ := List.pairwise_cons.mp ordered
    rw [cursorRows, List.map_cons, ih tail]
    congr 1
    exact List.map_congr_left (fun j hj => by rw [seekAgain k j (le j hj)])

theorem seekMember {V : Type} (k : Nat) (v : V) (rows : List (Nat × V))
    (sorted : rows.Pairwise (fun a b => a.1 < b.1)) :
    firstValue k (seekRows k rows) = some v ↔ (k,v) ∈ rows := by
  induction rows with
  | nil => simp [firstValue,seekRows]
  | cons r rs ih =>
    obtain ⟨lt,tail⟩ := List.pairwise_cons.mp sorted
    rcases r with ⟨x,y⟩
    by_cases h : x < k
    · have ne : k ≠ x := by omega
      simpa [seekRows,List.dropWhile_cons,h,ne] using ih tail
    · have absent : (k,v) ∉ rs := fun hm => h (lt _ hm)
      by_cases eq : x = k
      · simp [firstValue,seekRows,absent,eq,eq_comm]
      · simp [firstValue,seekRows,h,absent,eq,Ne.symm eq]


-- If the second probe reaches the exclusive fence, only the first goes down.
theorem singletonFence (a b fence : Nat) (tail : List Nat)
    (ordered : (b :: tail).Pairwise (· ≤ ·)) (first : a < fence) (next : fence ≤ b) :
    (a :: b :: tail).filter (fun k => decide (k < fence)) = [a] ∧
    (∀ k ∈ b :: tail, fence ≤ k) := by
  have right : ∀ k ∈ b :: tail, fence ≤ k := by
    intro k hk
    rcases List.mem_cons.mp hk with rfl | mem
    · exact next
    · exact Nat.le_trans next ((List.pairwise_cons.mp ordered).1 k mem)
  refine ⟨?_, right⟩
  have empty : (b :: tail).filter (fun k => decide (k < fence)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro k hk
    simp [Nat.not_lt.mpr (right k hk)]
  rw [List.filter_cons]
  simp [first, empty]

-- Each routed prefix uses one validated leaf. Under the routing
-- contract, concatenating the runs preserves duplicates and misses.
inductive BatchRuns {K V : Type} (get : K → Option V) :
    List K → List (Option V) → Prop where
  | done : BatchRuns get [] []
  | step {k : K} {ks tail : List K} {answers : List (Option V)}
      (leaf : K → Option V) (same : ∀ x ∈ k :: ks, leaf x = get x)
      (rest : BatchRuns get tail answers) :
      BatchRuns get ((k :: ks) ++ tail) (((k :: ks).map leaf) ++ answers)

theorem batchExact {K V : Type} {get : K → Option V} {keys answers}
    (runs : BatchRuns get keys answers) : answers = keys.map get := by
  induction runs with
  | done => rfl
  | step leaf same rest ih =>
    rw [List.map_append, ih, List.map_congr_left same]

-- A split saves the right suffix for the same ancestor, then descends
-- through the selected child for the prefix. The subtree contract is
-- required only for that prefix, including duplicate and missing keys.
inductive Resume {K V : Type} :
    (K → Option V) → List K → List (Option V) → Prop where
  | leaf {get ks answers} (run : BatchRuns get ks answers) : Resume get ks answers
  | split {get child : K → Option V} {ks : List K} {left right : List (Option V)}
      (n : Nat) (same : ∀ k ∈ ks.take n, child k = get k)
      (down : Resume child (ks.take n) left)
      (later : Resume get (ks.drop n) right) : Resume get ks (left ++ right)

theorem resumeExact {K V : Type} {get : K → Option V} {keys answers}
    (r : Resume get keys answers) : answers = keys.map get := by
  induction r with
  | leaf run => exact batchExact run
  | @split get child ks left right n same down later ih1 ih2 =>
    rw [ih1, ih2, List.map_congr_left same, ← List.map_append, List.take_append_drop]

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

-- A single FIFO projected into a root slot and the remaining address map.
def splitLookup (p : Pool) (root addr : Address) :=
  if addr = root then p.find? (fun f => f.addr == root)
  else (p.filter (fun f => f.addr != root)).find? (fun f => f.addr == addr)

theorem splitLookup_eq (p : Pool) (root addr : Address) :
    splitLookup p root addr = p.find? (fun f => f.addr == addr) := by
  unfold splitLookup
  split
  · subst addr
    rfl
  · rename_i different
    induction p with
    | nil => rfl
    | cons f fs ih =>
      by_cases atRoot : f.addr = root
      · simp [atRoot, Ne.symm different, ih]
      · simp [atRoot, ih, List.find?_cons]

def readAt (file : PageFile) (p : Pool) (addr : Address) :=
  match p.find? (fun f => f.addr == addr) with
  | none => file[addr]?.join
  | some f => some f.page

-- A tagged direct slot can collide with any requested address. The
-- overflow map is represented by the remaining resident frames.
theorem taggedRead_eq (file : PageFile) (slot : Frame) (overflow : Pool) (addr : Address) :
    (if slot.addr = addr then some slot.page else readAt file overflow addr) =
      readAt file (slot :: overflow) addr := by
  by_cases h : slot.addr = addr <;> simp [readAt, h]

theorem hit_or_miss {file : PageFile} {lim : Limit} {p : Pool}
    (h : Good file lim p) (a : Address) : readAt file p a = file[a]?.join := by
  unfold readAt
  split
  · rfl
  · rename_i f found
    have same : f.addr = a := by simpa using List.find?_some found
    rw [← same]
    exact (h.2.2 f (List.mem_of_find?_eq_some found)).symm

-- Only the first descent probes the session pool. The continuation includes
-- fence checks, ordered emission, window reads and early termination.
theorem scanDescentExact {α : Type} (file : PageFile) (lim : Limit)
    (path : List (Address × Pool))
    (valid : ∀ x ∈ path, Good file lim x.2)
    (resume : List (Option DiskPage) → α) :
    resume (path.map (fun x => readAt file x.2 x.1)) =
      resume (path.map (fun x => file[x.1]?.join)) := by
  apply congrArg resume
  apply List.map_congr_left
  intro x hx
  exact hit_or_miss (valid x hx) x.1

-- Zero-based path levels; pools may differ after every access.
theorem depthTrace (file : PageFile) (lim : Limit) (levels : Nat)
    (path : List (Nat × Address × Pool))
    (valid : ∀ x ∈ path, Good file lim x.2.2) :
    path.map (fun x => if x.1 < levels then readAt file x.2.2 x.2.1
                       else file[x.2.1]?.join) =
      path.map (fun x => file[x.2.1]?.join) := by
  apply List.map_congr_left
  intro x hx
  simp [hit_or_miss (valid x hx)]

-- A new depth may be chosen at every lookup, including repeated changes.
theorem adaptiveDepthTrace (file : PageFile) (lim : Limit)
    (runs : List (Nat × List (Nat × Address × Pool)))
    (valid : ∀ r ∈ runs, ∀ x ∈ r.2, Good file lim x.2.2) :
    runs.flatMap (fun r => r.2.map (fun x =>
      if x.1 < r.1 then readAt file x.2.2 x.2.1 else file[x.2.1]?.join)) =
    runs.flatMap (fun r => r.2.map (fun x => file[x.2.1]?.join)) := by
  simp only [List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro r hr
  exact depthTrace file lim r.1 r.2 (valid r hr)

-- Arbitrary slot selection (including collisions) for leaves and branches.
-- Both the overflow and direct residents belong to this pinned version.
theorem directTable_eq {file : PageFile} {lim : Limit} {overflow : Pool}
    (slots : Address → Option Frame) (sound : ∀ a f, slots a = some f →
      file[f.addr]?.join = some f.page)
    (valid : Good file lim overflow) (addr : Address) :
    (match slots addr with
      | some f => if f.addr = addr then some f.page else readAt file overflow addr
      | none => readAt file overflow addr) = file[addr]?.join := by
  cases h : slots addr with
  | none => exact hit_or_miss valid addr
  | some f =>
    by_cases eq : f.addr = addr
    · simpa [eq] using (sound addr f h).symm
    · simp [eq, hit_or_miss valid]

-- A separate address tag can be stale when the payload slot is empty.
-- The two orders of probing yield the same tagged frame or a miss.
theorem splitSlot_eq (addr tag : Address) (payload : Option (DiskPage × Nat)) :
    (if tag = addr then payload.map (fun p => Frame.mk tag p.1 p.2) else none) =
      (payload.map (fun p => Frame.mk tag p.1 p.2)).filter
        (fun f => decide (f.addr = addr)) := by
  cases payload <;> by_cases h : tag = addr <;> simp [Option.filter, h]

-- A collision may route to either tagged slot, even after the other
-- has been evicted. Both slots must belong to this pinned file.
theorem pairedTable_eq {file : PageFile} {lim : Limit} {overflow : Pool}
    (primary partner : Address → Option Frame)
    (sound : ∀ a f, primary a = some f → file[f.addr]?.join = some f.page)
    (other : ∀ a f, partner a = some f → file[f.addr]?.join = some f.page)
    (valid : Good file lim overflow) (addr : Address) :
    let choose := fun a => match primary a with
      | some f => if f.addr = a then some f else partner a
      | none => partner a
    (match choose addr with
      | some f => if f.addr = addr then some f.page else readAt file overflow addr
      | none => readAt file overflow addr) = file[addr]?.join := by
  intro choose
  apply directTable_eq choose _ valid
  intro a f h
  unfold choose at h
  split at h
  · split at h
    · cases h
      apply sound
      assumption
    · exact other a f h
  · exact other a f h

def cachedFile (file : PageFile) (lim : Limit) (reads : List Access) : PageFile :=
  List.ofFn fun i : Fin file.length => readAt file (warm file lim reads) i.val

theorem cachedFile_eq (file : PageFile) (lim : Limit) (reads : List Access) :
    cachedFile file lim reads = file := by
  apply List.ext_getElem
  · simp [cachedFile]
  · intro i _ hi
    simp [cachedFile,hit_or_miss (warm_good file lim reads)]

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
      exact ⟨List.cons_sublist_cons.mpr ih.1, List.nodup_cons.mpr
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
-- Successful prefix only. A failed attempt terminates the trace without
-- asserting anything about which generation survived that attempt.
inductive Acknowledged (synced : Nat → Prop) :
    Store → List Change → List Nat → Store → Prop where
  | stop (s) : Acknowledged synced s [] [] s
  | send {s b xs replies final}
      (ok : accepts s b) (distinct : (b.changes.map Prod.fst).Nodup)
      (barrier : synced (s.generation + 1))
      (next : Acknowledged synced (publish s b) xs replies final) :
      Acknowledged synced s (b.changes ++ xs)
        (List.replicate b.changes.length (s.generation + 1) ++ replies) final

theorem acknowledgedPrefix {synced : Nat → Prop} {s xs replies final}
    (trace : Acknowledged synced s xs replies final) :
    final.rows = run s.rows xs ∧ replies.length = xs.length ∧
    ∀ g ∈ replies, synced g ∧ s.generation < g := by
  induction trace with
  | stop => simp [run]
  | @send s b xs replies final ok distinct barrier next ih =>
    refine ⟨?_, by simp [ih.2.1], ?_⟩
    · rw [ih.1]
      simp only [publish, ok, ite_true, grouped_eq]
      simp only [run, List.foldl_append]
    · intro g hg
      rcases List.mem_append.mp hg with h | h
      · have eq := (List.mem_replicate.mp h).2
        subst g
        exact ⟨barrier, Nat.lt_succ_self _⟩
      · obtain ⟨sync, lt⟩ := ih.2.2 g h
        simp [publish, ok] at lt
        exact ⟨sync, by omega⟩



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


namespace MVCC

-- Point reads use [k,k]. An interval observes absence at every gap.
def observe (s : Values) (lo hi : Nat) : Values :=
  fun k => if lo ≤ k ∧ k ≤ hi then s k else none

inductive Program where
  | done
  | write (e : Change) (next : Program)
  | read (lo hi : Nat) (next : Values → Program)

structure Trace where
  reads : List (Nat × Nat × Values)
  edits : List Change

def execute (s : Values) : Program → Trace
  | .done => ⟨[], []⟩
  | .write e p =>
    let t := execute (put s e) p
    {t with edits := e :: t.edits}
  | .read l h next =>
    let answer := observe s l h
    let t := execute s (next answer)
    {t with reads := (l,h,answer) :: t.reads}

-- Validate the unmodified snapshots, even for a local overwrite.
def Valid (base now : Values) (t : Trace) : Prop :=
  (∀ q ∈ t.reads, observe base q.1 q.2.1 = observe now q.1 q.2.1) ∧
  (∀ e ∈ t.edits, base e.1 = now e.1)

theorem replay (base now : Values) (p : Program)
    (v : Valid base now (execute base p)) : execute base p = execute now p := by
  induction p generalizing base now with
  | done => rfl
  | read l h next ih =>
    have eq := v.1 (l,h,observe base l h) (by simp [execute])
    change observe base l h = observe now l h at eq
    have rest : Valid base now (execute base (next (observe base l h))) :=
      ⟨fun q hq => v.1 q (by simp [execute,hq]), v.2⟩
    simp only [execute, ← eq, ih _ base now rest]
  | write e p ih =>
    have rest : Valid (put base e) (put now e) (execute (put base e) p) := by
      constructor
      · intro q hq
        have same := v.1 q hq
        funext k
        by_cases hit : k = e.1
        · simp [observe,put,hit]
        · simpa [observe,put,hit] using congrFun same k
      · intro x hx
        have same := v.2 x (by simp [execute,hx])
        simp [put,same]
    simp only [execute, ih _ _ rest]

-- The lock orders successful commits. Each program may have started on
-- an arbitrary older snapshot. Only its grouped edits reach the latest root.
inductive History : Values → List Program → Values → Prop where
  | nil (s) : History s [] s
  | step (base now final : Values) (p : Program) (ps : List Program)
      (ok : Valid base now (execute base p))
      (tail : History (run now (grouped (execute base p).edits)) ps final) :
      History now (p :: ps) final

def sequential (s : Values) : List Program → Values
  | [] => s
  | p::ps => sequential (run s (execute s p).edits) ps

theorem serializable {s final : Values} {ps : List Program}
    (h : History s ps final) : final = sequential s ps := by
  induction h with
  | nil => rfl
  | step base now final p ps ok tail ih =>
    rw [ih, grouped_eq, replay base now p ok]
    rfl

def touches (t : Trace) (k : Nat) : Prop :=
  (∃ q ∈ t.reads, q.1 ≤ k ∧ k ≤ q.2.1) ∨ ∃ e ∈ t.edits, e.1 = k

theorem valid_iff (a b : Values) (t : Trace) :
    Valid a b t ↔ ∀ k, touches t k → a k = b k := by
  constructor
  · intro v k hk
    rcases hk with ⟨q,hq,hl,hh⟩ | ⟨e,he,rfl⟩
    · simpa [observe,hl,hh] using congrFun (v.1 q hq) k
    · exact v.2 e he
  · intro same
    constructor
    · intro q hq
      funext k
      unfold observe
      split
      · rename_i h
        exact same k (.inl ⟨q,hq,h⟩)
      · rfl
    · exact fun e he => same e.1 (.inr ⟨e,he,rfl⟩)

-- KeyRange: one complete range, plus point reads and blind writes.
theorem covered_valid (a b : Values) (t : Trace) (lo hi : Nat)
    (points : List Nat)
    (footprint : ∀ k, touches t k ↔ (lo ≤ k ∧ k ≤ hi) ∨ k ∈ points) :
    Valid a b t ↔ observe a lo hi = observe b lo hi ∧
      ∀ k ∈ points, ¬ (lo ≤ k ∧ k ≤ hi) → a k = b k := by
  rw [valid_iff]
  constructor
  · intro h
    refine ⟨?_, fun k hk _ => h k ((footprint k).mpr (.inr hk))⟩
    funext k
    unfold observe
    split
    · rename_i inside
      exact h k ((footprint k).mpr (.inl inside))
    · rfl
  · rintro ⟨scan, outside⟩ k hk
    by_cases inside : lo ≤ k ∧ k ≤ hi
    · simpa [observe,inside] using congrFun scan k
    · exact outside k (((footprint k).mp hk).resolve_left inside) inside

-- Each get carries the most recent interval at read time, if any.
-- Ranges are retained until commit; other includes blind writes.
def coveredRead (r : Nat × Option (Nat × Nat)) : Bool :=
  r.2.any (fun i => decide (i.1 ≤ r.1 ∧ r.1 ≤ i.2))

theorem tracked_valid (a b : Values) (t : Trace)
    (reads : List (Nat × Option (Nat × Nat))) (other : Nat → Prop)
    (kept : ∀ r ∈ reads, ∀ i, r.2 = some i → ∀ k, i.1 ≤ k → k ≤ i.2 → other k)
    (foot : ∀ k, touches t k ↔ other k ∨ ∃ r ∈ reads, r.1 = k) :
    Valid a b t ↔ ∀ k, (other k ∨ ∃ r ∈ reads, coveredRead r = false ∧ r.1 = k) → a k = b k := by
  rw [valid_iff]
  constructor
  · intro h k hk
    apply h k
    rw [foot]
    exact hk.imp_right fun ⟨r,m,_,e⟩ => ⟨r,m,e⟩
  · intro h k hk
    apply h k
    rcases (foot k).mp hk with e | ⟨r,m,rfl⟩
    · exact .inl e
    cases c : coveredRead r with
    | false => exact .inr ⟨r,m,c,rfl⟩
    | true =>
      cases e : r.2 with
      | none => simp [coveredRead,e] at c
      | some i =>
        simp [coveredRead,e] at c
        exact .inl (kept r m i e r.1 c.1 c.2)

theorem disjoint_valid (a : Values) (t : Trace) (xs : List Change)
    (free : ∀ e ∈ xs, ¬ touches t e.1) : Valid a (run a xs) t := by
  rw [valid_iff]
  intro k hk
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    have ne : k ≠ x.1 := fun h => free x (by simp) (h ▸ hk)
    exact (show a k = put a x k by simp [put,ne]).trans
      (ih (put a x) (fun e he => free e (by simp [he])))

theorem phantom_conflict (a b : Values) (t : Trace) (l h k : Nat) (answer : Values)
    (read : (l,h,answer) ∈ t.reads) (inside : l ≤ k ∧ k ≤ h)
    (changed : a k ≠ b k) : ¬ Valid a b t :=
  fun ok => changed ((valid_iff a b t).mp ok k (.inl ⟨_,read,inside⟩))

-- One entry per touched key. Outer none means untouched, inner none
-- means the key was absent. The left segment is older.
abbrev Delta := Option (Option String × Option String)

def combine : Delta → Delta → Delta
  | none, y => y
  | x, none => x
  | some (a,_), some (_,b) => some (a,b)

def Exact (s u : Values) (k : Nat) (d : Delta) : Prop :=
  match d with
  | none => s k = u k
  | some (x,y) => x = s k ∧ y = u k

theorem combine_exact {s t u : Values} {k : Nat} {a b : Delta}
    (ha : Exact s t k a) (hb : Exact t u k b) : Exact s u k (combine a b) := by
  cases a <;> cases b <;> simp [Exact,combine] at * <;> simp_all

-- Capture the previous value before every write, including repeated keys.
def record (s : Values) (k : Nat) : List Change → Delta
  | [] => none
  | e::xs => combine (if k = e.1 then some (s k,e.2) else none)
      (record (put s e) k xs)

theorem record_exact (s : Values) (k : Nat) (xs : List Change) :
    Exact s (run s xs) k (record s k xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih =>
    rw [record]
    apply combine_exact (t := put s e)
    · by_cases eq : k = e.1 <;> simp [Exact,eq,put]
    · exact ih _

-- A version chain runs from the pinned root through consecutive publications.
-- Compaction is represented by empty batches.
def current (s : Values) : List (List Change) → Values
  | [] => s
  | xs::rest => current (run s xs) rest

def history (s : Values) (k : Nat) : List (List Change) → Delta
  | [] => none
  | xs::rest => combine (record s k xs) (history (run s xs) k rest)

theorem history_exact (s : Values) (k : Nat) (vs : List (List Change)) :
    Exact s (current s vs) k (history s k vs) := by
  induction vs generalizing s with
  | nil => rfl
  | cons xs rest ih =>
    exact combine_exact (record_exact s k xs) (ih _)

def unchanged : Delta → Prop
  | none => True
  | some (a,b) => a = b

def HistoryValid (s : Values) (vs : List (List Change)) (t : Trace) : Prop :=
  ∀ k, touches t k → unchanged (history s k vs)

theorem history_iff_scan (s : Values) (vs : List (List Change)) (t : Trace) :
    HistoryValid s vs t ↔ Valid s (current s vs) t := by
  rw [valid_iff]
  unfold HistoryValid
  apply forall_congr'
  intro k
  have h := history_exact s k vs
  cases eq : history s k vs <;> simp [eq,Exact,unchanged] at * <;> simp_all

theorem history_replay (s : Values) (vs : List (List Change)) (p : Program)
    (ok : HistoryValid s vs (execute s p)) :
    execute s p = execute (current s vs) p :=
  replay _ _ _ ((history_iff_scan _ _ _).mp ok)

-- A generation can contain many ordered blocks. Equal keys stay together.
structure Segment where
  base : Nat
  lo : Nat
  hi : Nat
  rows : List Change
  covers : ∀ e ∈ rows, lo ≤ e.1 ∧ e.1 ≤ hi

def watermark (now : Nat) (pins : List Nat) := pins.foldr min now

theorem watermark_le (now b : Nat) (pins : List Nat) (live : b ∈ pins) :
    watermark now pins ≤ b := by
  induction pins with
  | nil => simp at live
  | cons x xs ih =>
    change min x (watermark now xs) ≤ b
    rcases List.mem_cons.mp live with h|h
    · omega
    · have := ih h; omega

-- extra is arbitrary retention (young generations or exhausted budget).
def sweep (now : Nat) (pins : List Nat) (extra : Nat → Bool) (log : List Segment) :=
  log.filter fun x => decide (watermark now pins ≤ x.base) || extra x.base

def needed (b : Nat) (log : List Segment) :=
  log.filter fun x => decide (b ≤ x.base)

theorem gc_safe (now b : Nat) (pins : List Nat) (live : b ∈ pins)
    (extra : Nat → Bool) (log : List Segment) :
    needed b (sweep now pins extra log) = needed b log := by
  have le := watermark_le now b pins live
  induction log with
  | nil => rfl
  | cons x xs ih =>
    unfold sweep needed at *
    by_cases h : b ≤ x.base
    · have keep := Nat.le_trans le h
      simp [h,keep,ih]
    · by_cases keep : watermark now pins ≤ x.base <;> cases e : extra x.base <;>
        simp [h,keep,e,ih]

-- A block qualifies if any requested point or interval overlaps its fences.
structure Query (t : Trace) where
  ranges : List (Nat × Nat)
  cover : ∀ k, touches t k → ∃ r ∈ ranges, r.1 ≤ k ∧ k ≤ r.2

def intersects {t : Trace} (q : Query t) (x : Segment) :=
  q.ranges.any fun r => decide (r.1 ≤ x.hi ∧ x.lo ≤ r.2)

theorem skip_safe {t : Trace} (q : Query t) (s : Values) (x : Segment)
    (skip : intersects q x = false) (k : Nat) (hit : touches t k) :
    run s x.rows k = s k := by
  obtain ⟨r,hr,hl,hh⟩ := q.cover k hit
  have absent : ∀ e ∈ x.rows, k ≠ e.1 := by
    intro e he eq
    obtain ⟨a,b⟩ := x.covers e he
    have yes : intersects q x = true := List.any_eq_true.mpr
      ⟨r,hr,decide_eq_true (by omega)⟩
    simp [skip] at yes
  generalize x.rows = xs at absent ⊢
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih =>
    change run (put s e) xs k = _
    rw [ih _ (fun y hy => absent y (by simp [hy]))]
    simp [put,absent e (by simp)]

theorem run_point (a b : Values) (k : Nat) (same : a k = b k) (xs : List Change) :
    run a xs k = run b xs k := by
  induction xs generalizing a b with
  | nil => exact same
  | cons e xs ih => exact ih (put a e) (put b e) (by simp [put,same])

theorem index_point {t : Trace} (q : Query t) (log : List Segment)
    (a b : Values) (k : Nat) (hit : touches t k) (same : a k = b k) :
    current a ((log.filter (intersects q)).map Segment.rows) k =
    current b (log.map Segment.rows) k := by
  induction log generalizing a b with
  | nil => exact same
  | cons x xs ih =>
    cases f : intersects q x with
    | false =>
      simp only [List.filter_cons,f, Bool.false_eq_true, ↓reduceIte,List.map_cons,current]
      exact ih _ _ (same.trans (skip_safe q b x f k hit).symm)
    | true =>
      simp only [List.filter_cons,f,↓reduceIte,List.map_cons,current]
      exact ih _ _ (run_point a b k same x.rows)

theorem indexed_gc_iff_scan (s : Values) (t : Trace) (q : Query t)
    (now b : Nat) (pins : List Nat) (live : b ∈ pins)
    (extra : Nat → Bool) (log : List Segment) :
    HistoryValid s (((needed b (sweep now pins extra log)).filter (intersects q)).map Segment.rows) t
      ↔ Valid s (current s ((needed b log).map Segment.rows)) t := by
  rw [gc_safe now b pins live, history_iff_scan,valid_iff,valid_iff]
  apply forall_congr'
  intro k
  exact ⟨fun h hit => (h hit).trans (index_point q _ s s k hit rfl),
    fun h hit => (h hit).trans (index_point q _ s s k hit rfl).symm⟩

namespace Collection

inductive Strategy where
  | watermarkGC | references | markSweep

-- One root per distinct active generation. Recount at the sweep.
def references (pins : List Nat) (g : Nat) :=
  (pins.filter (fun b => decide (b ≤ g))).length

-- Verified predecessor links in newest-first order. A compaction link
-- may skip a generation. Unpublished files are absent from this chain.
def mark (stop : Nat) : List Nat → List Nat
  | [] => []
  | g::gs => if stop ≤ g then g :: mark stop gs else []

theorem marked {stop g : Nat} {chain : List Nat}
    (sorted : chain.Pairwise (· > ·)) (inside : g ∈ chain) (le : stop ≤ g) :
    g ∈ mark stop chain := by
  induction chain with
  | nil => simp at inside
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp sorted
    rcases List.mem_cons.mp inside with h|h
    · subst x; simp [mark,le]
    · have gt := first g h
      have keep : stop ≤ x := by omega
      simp [mark,keep,ih rest h]

def protect (mode : Strategy) (now : Nat) (pins chain : List Nat) (g : Nat) : Bool :=
  match mode with
  | .watermarkGC => decide (watermark now pins ≤ g)
  | .references => decide (0 < references pins g)
  | .markSweep => decide (g ∈ mark (watermark now pins) chain)

theorem protected_live (mode : Strategy) (now b g : Nat) (pins chain : List Nat)
    (sorted : chain.Pairwise (· > ·)) (inside : g ∈ chain)
    (live : b ∈ pins) (le : b ≤ g) : protect mode now pins chain g = true := by
  have low := Nat.le_trans (watermark_le now b pins live) le
  cases mode with
  | watermarkGC => exact decide_eq_true low
  | references =>
    have mem : b ∈ pins.filter (fun p => decide (p ≤ g)) :=
      List.mem_filter.mpr ⟨live,decide_eq_true le⟩
    exact decide_eq_true (List.length_pos_of_mem mem)
  | markSweep => exact decide_eq_true (marked sorted inside low)

-- Policy only adds retention. This quantifies over all retention choices,
-- including a budget computed from the other deletions in the sweep.
def collect (mode : Strategy) (now : Nat) (pins chain : List Nat)
    (extra : Nat → Bool) (log : List Segment) :=
  log.filter fun x => protect mode now pins chain x.base || extra x.base

theorem safe (mode : Strategy) (now b : Nat) (pins chain : List Nat)
    (extra : Nat → Bool) (log : List Segment)
    (sorted : chain.Pairwise (· > ·)) (live : b ∈ pins)
    (complete : ∀ x ∈ log, b ≤ x.base → x.base ∈ chain) :
    needed b (collect mode now pins chain extra log) = needed b log := by
  induction log with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun y hy => complete y (by simp [hy]))
    unfold collect needed at *
    by_cases h : b ≤ x.base
    · have keep := protected_live mode now b x.base pins chain sorted
        (complete x (by simp) h) live h
      simp [h,keep,tail]
    · cases e : protect mode now pins chain x.base <;> cases f : extra x.base <;>
        simp [h,e,f,tail]

theorem equivalent (mode : Strategy) (now b : Nat) (pins chain : List Nat)
    (extra : Nat → Bool) (log : List Segment)
    (sorted : chain.Pairwise (· > ·)) (live : b ∈ pins)
    (complete : ∀ x ∈ log, b ≤ x.base → x.base ∈ chain)
    (s : Values) (t : Trace) (q : Query t) :
    HistoryValid s (((needed b (collect mode now pins chain extra log)).filter
      (intersects q)).map Segment.rows) t ↔
    Valid s (current s ((needed b log).map Segment.rows)) t := by
  rw [safe mode now b pins chain extra log sorted live complete]
  simpa only [gc_safe now b pins live] using
    indexed_gc_iff_scan s t q now b pins live extra log

-- Fix any transaction that stays live over the interval. Forecasts, timing,
-- budget and mode may change arbitrarily between observations. Compare to
-- a shadow log with the same publications and no collection at all.
inductive Adaptive (b : Nat) : List Segment → List Segment → Prop where
  | start (log) : Adaptive b log log
  | publish {full kept} (prior : Adaptive b full kept) (fresh : List Segment) :
      Adaptive b (full ++ fresh) (kept ++ fresh)
  | defer {full kept} (prior : Adaptive b full kept) : Adaptive b full kept
  | step {full kept} (prior : Adaptive b full kept)
      (mode : Strategy) (now : Nat) (pins chain : List Nat) (extra : Nat → Bool)
      (sorted : chain.Pairwise (· > ·)) (live : b ∈ pins)
      (complete : ∀ x ∈ kept, b ≤ x.base → x.base ∈ chain) :
      Adaptive b full (collect mode now pins chain extra kept)

theorem adaptive_safe {b : Nat} {full kept : List Segment}
    (h : Adaptive b full kept) : needed b kept = needed b full := by
  induction h with
  | start => rfl
  | publish _ _ ih => simp only [needed,List.filter_append] at *; rw [ih]
  | defer _ ih => exact ih
  | step _ mode now pins chain extra sorted live complete ih =>
    exact (safe mode now b pins chain extra _ sorted live complete).trans ih

theorem adaptive_iff_scan {b : Nat} {full kept : List Segment}
    (h : Adaptive b full kept) (s : Values) (t : Trace) (q : Query t) :
    HistoryValid s (((needed b kept).filter (intersects q)).map Segment.rows) t ↔
    Valid s (current s ((needed b full).map Segment.rows)) t := by
  rw [adaptive_safe h, history_iff_scan,valid_iff,valid_iff]
  apply forall_congr'
  intro k
  exact ⟨fun ok hit => (ok hit).trans (index_point q _ s s k hit rfl),
    fun ok hit => (ok hit).trans (index_point q _ s s k hit rfl).symm⟩

theorem adaptive_replay {b : Nat} {full kept : List Segment}
    (h : Adaptive b full kept) (s : Values) (p : Program) (q : Query (execute s p))
    (ok : HistoryValid s (((needed b kept).filter (intersects q)).map Segment.rows)
      (execute s p)) :
    execute s p = execute (current s ((needed b full).map Segment.rows)) p :=
  replay _ _ _ ((adaptive_iff_scan h s _ q).mp ok)

end Collection
end MVCC
end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

-- Model only the durability requested of a successful local barrier.
-- Both primitives must persist bytes and retrieval metadata. Timestamp
-- persistence is immaterial for a validated, fixed-length anchor.
inductive SlotBarrier where
  | full | data

def selectBarrier (optIn existing fixedSize : Bool) : SlotBarrier :=
  if optIn && existing && fixedSize then .data else .full

def SlotBarrier.covers (mode : SlotBarrier) (bytes retrieval timestamps : Prop) :=
  bytes ∧ retrieval ∧ (mode = .full → timestamps)

theorem slotBarrier {optIn existing fixedSize : Bool} {bytes retrieval timestamps : Prop}
    (ok : (selectBarrier optIn existing fixedSize).covers bytes retrieval timestamps) :
    bytes ∧ retrieval ∧ ((existing && fixedSize) = false → timestamps) := by
  refine ⟨ok.1, ok.2.1, fun h => ok.2.2 ?_⟩
  cases existing <;> cases fixedSize <;> simp_all [selectBarrier]

-- The prefix ends after the page barrier and root publication. A successful
-- slot barrier allows confirmation; a failed one makes no such claim.
theorem slotRestart {depth : Nat} {codec : String} {s next : History}
    {kind : RestartKind} {disk : Disk} {optIn existing fixedSize : Bool}
    {bytes retrieval timestamps : Prop}
    (trace : Trace depth codec (initial codec) s)
    (ok : (selectBarrier optIn existing fixedSize).covers bytes retrieval timestamps)
    (persisted : bytes → retrieval → Restart s.afterConfirm kind disk next) :
    next.visible.AtLeast s.afterConfirm.confirmed ∧
    reopen depth codec disk = some next.visible.view := by
  obtain ⟨b,r,_⟩ := slotBarrier ok
  exact restart_from_empty depth codec (.snoc trace (.confirm s)) (persisted b r)

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

theorem redoIdempotent (s : Values) (xs : List Change) :
    run (run s xs) xs = run s xs := by
  funext k
  have effect : (∀ a : Values, run a xs k = a k) ∨
      (∀ a b : Values, run a xs k = run b xs k) := by
    induction xs with
    | nil => exact .inl (fun _ => rfl)
    | cons e tail ih =>
      have step (a : Values) : run a (e :: tail) = run (put a e) tail := rfl
      rcases ih with h | h
      · by_cases hit : k = e.1
        · right; intro a b; rw [step, step, h, h]; simp [put, hit]
        · left; intro a; rw [step, h]; simp [put, hit]
      · right; intro a b; exact h (put a e) (put b e)
  exact effect.elim (fun h => h _) (fun h => h _ _)

-- Before publication the full log is required. After publication either
-- the full log or an empty one can survive atomic length retirement.
theorem redoCheckpoint (s : Values) (xs later : List Change)
    (published retired : Bool) (order : retired = true → published = true) :
    let base := if published then run s (grouped xs) else s
    let log := if retired then [] else xs
    run base (log ++ later) = run s (xs ++ later) := by
  have append (a : Values) (ys : List Change) :
      run a (ys ++ later) = run (run a ys) later := List.foldl_append
  cases published <;> cases retired <;>
    simp_all [grouped_eq, redoIdempotent]

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

-- A new key costs one slot. A replacement still occupies one slot if
-- pressure on bytes required flushing the old overlay first.
theorem redoBounds (keys bytes k b size : Nat) (fresh : Bool)
    (positive : 0 < keys) (fits : size ≤ bytes)
    (hk : k ≤ keys) (hb : b ≤ bytes) :
    let flush := size > bytes - b ∨ (k = keys ∧ fresh = true)
    (if flush then 1 else k + (if fresh then 1 else 0)) ≤ keys ∧
    (if flush then size else b + size) ≤ bytes := by
  cases fresh <;> simp <;> split <;> omega

-- Any sequence of completed checkpoints, followed by a possible crash
-- during one more checkpoint and then further writes.
theorem boundedCycles (s : Values) (chunks : List (List Change)) (tail later : List Change)
    (published retired : Bool) (order : retired = true → published = true) :
    let current := chunks.foldl (fun a xs => run a (grouped xs)) s
    let base := if published then run current (grouped tail) else current
    let log := if retired then [] else tail
    run base (log ++ later) = run s (chunks.flatten ++ (tail ++ later)) := by
  induction chunks generalizing s with
  | nil => exact redoCheckpoint s tail later published retired order
  | cons xs rest ih =>
    simp only [List.foldl_cons, List.flatten_cons, List.append_assoc]
    rw [grouped_eq s xs]
    have step (ys : List Change) : run s (xs ++ ys) = run (run s xs) ys := List.foldl_append
    rw [step]
    exact ih (run s xs)

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

-- Later records take priority. Keep absence distinct from a deletion.
def overlayAt (k : Nat) : List Change → Option (Option String)
  | [] => none
  | e :: rest => (overlayAt k rest).orElse fun _ =>
      if e.1 = k then some e.2 else none

theorem overlayRun (k : Nat) (base : Values) (xs : List Change) :
    (overlayAt k xs).getD (base k) = run base xs k := by
  induction xs generalizing base with
  | nil => rfl
  | cons e rest ih =>
    change _ = run (put base e) rest k
    rw [← ih, overlayAt]
    cases overlayAt k rest <;> simp [Option.orElse,put, eq_comm]
    split <;> rfl

theorem pipelineRead (k : Nat) (base : Values) (older newer : List Change) :
    (overlayAt k newer).getD ((overlayAt k older).getD (base k)) =
    run base (older ++ newer) k := by
  rw [overlayRun, overlayRun]
  simp [run]

theorem pipelineRecover (k : Nat) (base : Values) (older newer : List Change)
    (published retired : Bool) (order : retired = true → published = true) :
    let disk := if published then run base (grouped older) else base
    let surviving := if retired then [] else older
    run disk (surviving ++ newer) k =
      (overlayAt k newer).getD ((overlayAt k older).getD (base k)) := by
  rw [pipelineRead]
  exact congrFun (redoCheckpoint base older newer published retired order) k

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

-- Directory sync after unlink precedes creation of an empty successor.
-- Its name may survive even before the worker returns the synced handle.
def epochNames (first : Nat) (removed spare : Bool) : List Nat :=
  (if removed then [] else [first]) ++ [first+1] ++
    (if spare then [first+2] else [])

theorem preparedEpochs (first : Nat) (removed spare : Bool)
    (barrier : spare = true → removed = true) :
    let names := epochNames first removed spare
    names = [first, first+1] ∨ names = [first+1] ∨ names = [first+1, first+2] := by
  cases removed <;> cases spare <;> simp_all [epochNames]

-- If the newer empty file survives, recovery publishes the active segment
-- before opening it. Otherwise that same segment remains the live log.
theorem preparedRecovery (s : Values) (sealed live later : List Change)
    (published removed spare : Bool)
    (commit : removed = true → published = true)
    (barrier : spare = true → removed = true) :
    let base := if published then run s (grouped sealed) else s
    let recovered := if spare then run base (grouped live)
                     else run base ((if removed then [] else sealed) ++ live)
    run recovered later = run s (sealed ++ live ++ later) := by
  have append (a : Values) (xs ys : List Change) :
      run a (xs ++ ys) = run (run a xs) ys := List.foldl_append
  cases spare with
  | false =>
    rw [append s (sealed ++ live) later]
    exact congrArg (fun a => run a later) (redoCheckpoint s sealed live published removed commit)
  | true =>
    have gone := barrier rfl
    have done := commit gone
    simp only [done, ite_true, grouped_eq, append]

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions.MVCC

-- One anchor critical section. Only install a captured version after
-- acquiring its pin and history subscription.
def captureLatest (previous latest : Store) (pins : List Nat) (ok : Bool) :=
  if ok then (latest, latest.generation :: pins) else (previous, pins)

theorem captureLatestSafe (previous latest : Store) (pins : List Nat)
    (t : Trace) (q : Query t) (now : Nat) (extra : Nat → Bool) (log : List Segment) :
    captureLatest previous latest pins false = (previous, pins) ∧
    let cap := captureLatest previous latest pins true
    cap.1 = latest ∧
    (HistoryValid cap.1.rows (((needed cap.1.generation (sweep now cap.2 extra log)).filter
      (intersects q)).map Segment.rows) t ↔
     Valid latest.rows (current latest.rows ((needed latest.generation log).map Segment.rows)) t) := by
  refine ⟨rfl, rfl, ?_⟩
  exact indexed_gc_iff_scan latest.rows t q now latest.generation
    (latest.generation :: pins) (by simp) extra log

end PersistCollections.BPlusTree.Cow.Sessions.MVCC

namespace PersistCollections.BPlusTree.Cow.Sessions

variable {A R : Type}

-- Reference execution immediately replaces each key and records its reply.
def updateSerial (f : Option String → A → String × R) :
    Values → List (Nat × A) → Values × List R
  | s, [] => (s, [])
  | s, (k,a)::xs =>
    let v := f (s k) a
    let tail := updateSerial f (put s (k, some v.1)) xs
    (tail.1, v.2 :: tail.2)

-- Before publication a repeated key reads the most recent staged value.
def stageUpdates (f : Option String → A → String × R) (s : Values) :
    List Change → List (Nat × A) → List Change × List R
  | pending, [] => (pending, [])
  | pending, (k,a)::xs =>
    let v := f ((overlayAt k pending).getD (s k)) a
    let tail := stageUpdates f s (pending ++ [(k, some v.1)]) xs
    (tail.1, v.2 :: tail.2)

theorem groupedUpdates (f : Option String → A → String × R) (s : Values)
    (pending : List Change) (requests : List (Nat × A)) :
    let staged := stageUpdates f s pending requests
    (run s (grouped staged.1), staged.2) = updateSerial f (run s pending) requests := by
  induction requests generalizing pending with
  | nil => simp [stageUpdates, grouped_eq, updateSerial]
  | cons x xs ih =>
    rcases x with ⟨k,a⟩
    have step (e : Change) : run s (pending ++ [e]) = put (run s pending) e := by
      simp [run]
    have tail := ih (pending ++ [(k, some (f (run s pending k) a).1)])
    rw [step] at tail
    simp only [stageUpdates, overlayRun, updateSerial]
    exact congrArg (fun p : Values × List R => (p.1, (f (run s pending k) a).2 :: p.2)) tail

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

-- Successful encodings only. The predicate includes framing and record
-- limits; a singleton must still pass the writer's absolute size check.
def packRows {α : Type} (fits : List α → Bool) : Nat → List α → List (List α)
  | 0, xs => [xs]
  | fuel+1, xs =>
    if xs.length ≤ 1 ∨ fits xs then [xs]
    else packRows fits fuel (xs.take (xs.length / 2)) ++
         packRows fits fuel (xs.drop (xs.length / 2))

theorem packExact {α : Type} (fits : List α → Bool) (fuel : Nat) (xs : List α)
    (pos : 0 < xs.length) (enough : xs.length ≤ fuel) :
    (packRows fits fuel xs).flatten = xs ∧
    ∀ page ∈ packRows fits fuel xs, 0 < page.length ∧ page.length ≤ xs.length ∧
      (page.length = 1 ∨ fits page = true) := by
  induction fuel generalizing xs with
  | zero => omega
  | succ n ih =>
    rw [packRows]
    split
    · rename_i stop
      refine ⟨by simp, ?_⟩
      intro page h
      have eq : page = xs := by simpa using h
      subst page
      exact ⟨pos, Nat.le_refl _, stop.imp (fun h => by omega) id⟩
    · rename_i more
      have big : 1 < xs.length := by omega
      obtain ⟨l,lh⟩ := ih (xs.take (xs.length / 2)) (by simp; omega) (by simp; omega)
      obtain ⟨r,rh⟩ := ih (xs.drop (xs.length / 2)) (by simp; omega) (by simp; omega)
      refine ⟨by rw [List.flatten_append,l,r,List.take_append_drop], ?_⟩
      intro page mem
      rcases List.mem_append.mp mem with h | h
      · obtain ⟨p,b,f⟩ := lh page h
        exact ⟨p, Nat.le_trans b (by simp; omega), f⟩
      · obtain ⟨p,b,f⟩ := rh page h
        exact ⟨p, Nat.le_trans b (by simp), f⟩

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

-- Blocks already contain the result of merging sorted edits. An untouched
-- block retains its link. Compaction selects every block for repacking.
def repack {α : Type} (fits : List α → Bool) (blocks : List (Bool × List α)) :=
  blocks.flatMap fun b => if b.1 then packRows fits b.2.length b.2 else [b.2]

theorem repackExact {α β : Type} (fits : List α → Bool) (blocks : List (Bool × List α))
    (live : ∀ b ∈ blocks, 0 < b.2.length) (observe : List α → β) :
    observe (repack fits blocks).flatten = observe (blocks.flatMap Prod.snd) := by
  apply congrArg observe
  induction blocks with
  | nil => rfl
  | cons b rest ih =>
    have head := (packExact fits b.2.length b.2 (live b (by simp)) (Nat.le_refl _)).1
    have tail := ih (fun x h => live x (by simp [h]))
    unfold repack at *
    cases h : b.1 <;> simp [h, head, tail]

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

-- Successful probes consume prefixes. The size predictor need not be accurate.
inductive Hinted {α : Type} (fits : List α → Bool) : List α → List (List α) → Prop where
  | nil : Hinted fits [] []
  | step (xs : List α) (n : Nat) {tail : List (List α)}
      (pos : 0 < n) (bound : n ≤ xs.length) (fan : n ≤ 16)
      (ok : n = 1 ∨ fits (xs.take n) = true)
      (next : Hinted fits (xs.drop n) tail) : Hinted fits xs (xs.take n :: tail)

theorem retryProgress (n estimate : Nat) (h : 1 < n) :
    0 < min (max estimate 1) (n - 1) ∧ min (max estimate 1) (n - 1) < n := by
  omega

theorem hintedExact {α : Type} {fits : List α → Bool} {xs : List α}
    {out : List (List α)} (run : Hinted fits xs out) :
    out.flatten = xs ∧ ∀ l ∈ out, 0 < l.length ∧ l.length ≤ 16 ∧
      (l.length = 1 ∨ fits l = true) := by
  induction run with
  | nil => simp
  | step xs n pos bound fan ok next ih =>
    constructor
    · simp [ih.1]
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | h
      · rw [List.length_take, Nat.min_eq_left bound]
        exact ⟨pos, fan, ok⟩
      · exact ih.2 l h

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

-- An additive sequence codec contributes no per-element framing beyond enc.
-- The offset for each prefix is the length of that prefix's byte stream.
theorem fragmentSlice {α : Type} (enc : α → List UInt8) (left mid right : List α) :
    (((left ++ mid ++ right).flatMap enc).drop (left.flatMap enc).length).take
      (mid.flatMap enc).length = mid.flatMap enc := by
  simp [List.flatMap_append, List.append_assoc]

theorem fragmentPacking {α : Type} (enc : α → List UInt8) (header : Nat → List UInt8)
    (whole : List α → List UInt8)
    (codec : ∀ ys, whole ys = header ys.length ++ ys.flatMap enc)
    (limit : Nat) (rows : List α) :
    packRows (fun ys => decide ((header ys.length).length + (ys.flatMap enc).length ≤ limit))
      rows.length rows =
    packRows (fun ys => decide ((whole ys).length ≤ limit)) rows.length rows := by
  simp only [codec, List.length_append]

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection

-- Only consecutive idle samples with the same live pin set a countdown.
-- Reset, error, a changed pin or a productive sweep clears the countdown.
def throttleDelay (limit previous : Nat) (sameIdle : Bool) :=
  if sameIdle then min limit (max 1 (min (2^64 - 1) (previous * 2))) else 0

inductive Skips : Nat → Nat → Prop where
  | due : Skips 0 0
  | wait {remaining n} (next : Skips remaining n) : Skips (remaining + 1) (n + 1)

theorem throttleBound (limit previous : Nat) (sameIdle : Bool) :
    ∃ n ≤ limit, Skips (throttleDelay limit previous sameIdle) n := by
  have count : ∀ k, Skips k k := by
    intro k
    induction k with
    | zero => exact .due
    | succ _ ih => exact .wait ih
  refine ⟨_, ?_, count _⟩
  unfold throttleDelay
  split <;> omega

theorem throttleSafe {b : Nat} {full kept : List Segment} {remaining n : Nat}
    (prior : Adaptive b full kept) (ticks : Skips remaining n) :
    n = remaining ∧ needed b kept = needed b full := by
  induction ticks with
  | due => exact ⟨rfl, adaptive_safe prior⟩
  | wait _ ih => exact ⟨congrArg Nat.succ ih.1, adaptive_safe (.defer prior)⟩

end PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection

namespace PersistCollections.BPlusTree.Cow.Sessions

def leafGap (tail size unit : Nat) :=
  let left := unit - tail % unit
  if size ≤ unit ∧ left < size then left else 0

theorem leafContained (tail size unit : Nat) (u : 0 < unit) (s : 0 < size) :
    leafGap tail size unit < size ∧
    (size ≤ unit → (tail + leafGap tail size unit) % unit + size ≤ unit) ∧
    (unit < size → leafGap tail size unit = 0) := by
  have bound := Nat.mod_lt tail u
  unfold leafGap
  dsimp
  split
  · have eq : (tail + (unit - tail % unit)) % unit = 0 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show unit - tail % unit < unit by omega)]
      rw [Nat.add_sub_of_le (Nat.le_of_lt bound), Nat.mod_self]
    rw [eq]
    omega
  · simp only [Nat.add_zero]
    exact ⟨s, fun _ => by omega, fun _ => trivial⟩

-- Readers use absolute links. No assumptions about the contents of the gap.
theorem gappedRecord (old gap record later : List UInt8) :
    (old ++ gap ++ record ++ later).take old.length = old ∧
    ((old ++ gap ++ record ++ later).drop (old.length + gap.length)).take record.length
      = record := by
  rw [← List.length_append]
  constructor
  · simp [List.append_assoc]
  · rw [List.append_assoc (old ++ gap), List.drop_left]
    simp

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

-- Total padding in a contiguous run of encoded leaves. Sizes include
-- framing. This excludes branches, manifests and other generations.
def padding (unit tail : Nat) : List Nat → Nat
  | [] => 0
  | n :: ns =>
    let gap := leafGap tail n unit
    gap + padding unit (tail + gap + n) ns

theorem paddingBound (unit tail : Nat) (u : 0 < unit) (sizes : List Nat)
    (positive : ∀ n ∈ sizes, 0 < n) :
    padding unit tail sizes + sizes.length ≤ sizes.sum := by
  induction sizes generalizing tail with
  | nil => simp [padding]
  | cons n ns ih =>
    have gap := (leafContained tail n unit u (positive n (by simp))).1
    have rest := ih (tail + leafGap tail n unit + n) (fun x h => positive x (by simp [h]))
    simp only [padding, List.length_cons, List.sum_cons]
    omega

theorem predictedLayout {α : Type} (size : List α → Nat) (unit tail : Nat)
    (u : 0 < unit) (positive : ∀ l, 0 < size l)
    {xs : List α} {out : List (List α)}
    (run : Hinted (fun l => decide (size l ≤ unit)) xs out) :
    out.flatten = xs ∧
    padding unit tail (out.map size) + out.length ≤ (out.map size).sum ∧
    ∀ l ∈ out, ∀ start, unit < size l → l.length = 1 ∧ leafGap start (size l) unit = 0 := by
  obtain ⟨same, valid⟩ := hintedExact run
  refine ⟨same, ?_, ?_⟩
  · rw [← List.length_map (f := size)]
    apply paddingBound unit tail u
    intro n h
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp h
    exact positive l
  · intro l h start big
    refine ⟨?_, (leafContained start (size l) unit u (positive l)).2.2 big⟩
    rcases (valid l h).2.2 with one | fits
    · exact one
    · exact False.elim ((Nat.not_le_of_gt big) (of_decide_eq_true fits))

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

-- Under Linux's successful O_SYNC write contract each completed short
-- write extends the durable byte prefix. With a trailing data barrier,
-- durability is claimed only after the whole frame and barrier succeed.
def syncedChunks (stable : List UInt8) : List (List UInt8) → List UInt8
  | [] => stable
  | part :: rest => syncedChunks (stable ++ part) rest

theorem syncedPrefix (stable : List UInt8) (parts : List (List UInt8)) :
    syncedChunks stable parts = stable ++ parts.flatten := by
  induction parts generalizing stable with
  | nil => simp [syncedChunks]
  | cons p ps ih => simp [syncedChunks, ih, List.append_assoc]

theorem redoBarrier (stable frame : List UInt8) (parts : List (List UInt8))
    (complete : parts.flatten = frame) (s : Values) (log : List Change)
    (putFrame : Change) (published retired : Bool)
    (order : retired = true → published = true) :
    syncedChunks stable parts = stable ++ frame ∧
    (let base := if published then run s (grouped log) else s
     let surviving := if retired then [] else log
     run base (surviving ++ [putFrame]) = run s (log ++ [putFrame])) := by
  exact ⟨by rw [syncedPrefix, complete], redoCheckpoint s log [putFrame] published retired order⟩

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

-- One barrier for independent puts. Recovery may expose any completely
-- decoded prefix. Duplicates are interpreted in submission order.
theorem redoGroupPrefix (s : Values) (prior batch : List Change) (n : Nat)
    (published retired : Bool) (order : retired = true → published = true) :
    let base := if published then run s (grouped prior) else s
    let surviving := if retired then [] else prior
    run base (surviving ++ batch.take n) = run (run s prior) (batch.take n) := by
  dsimp only
  rw [redoCheckpoint s prior (batch.take n) published retired order]
  exact List.foldl_append

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

-- The last submitted group can be interrupted at any frame boundary.
-- A completed older publication may also have prepared a spare file.
theorem pipelineGroupPrefix (s : Values) (sealed active batch later : List Change)
    (n : Nat) (published removed spare : Bool)
    (commit : removed = true → published = true)
    (barrier : spare = true → removed = true) :
    let live := active ++ batch.take n
    let base := if published then run s (grouped sealed) else s
    let recovered := if spare then run base (grouped live)
                     else run base ((if removed then [] else sealed) ++ live)
    run recovered later = run (run (run s (sealed ++ active)) (batch.take n)) later := by
  have h := preparedRecovery s sealed (active ++ batch.take n) later
    published removed spare commit barrier
  simpa only [List.append_assoc, run, List.foldl_append] using h

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

-- A record includes any alignment gap. A large record bypasses the
-- staging buffer after draining it. The empty suffix triggers final flush.
def stageRecords (limit : Nat) (written pending : List UInt8) :
    List (List UInt8) → List UInt8
  | [] => written ++ pending
  | row :: rest =>
    if row.length > limit then
      stageRecords limit (written ++ pending ++ row) [] rest
    else if row.length > limit - pending.length then
      stageRecords limit (written ++ pending) row rest
    else stageRecords limit written (pending ++ row) rest

theorem stagedBytes (limit : Nat) (written pending : List UInt8)
    (rows : List (List UInt8)) :
    stageRecords limit written pending rows = written ++ pending ++ rows.flatten := by
  induction rows generalizing written pending with
  | nil => simp [stageRecords]
  | cons row rest ih =>
    rw [stageRecords]
    split
    · simp [ih,List.append_assoc]
    · split <;> simp [ih,List.append_assoc]

theorem stageBound (limit used next : Nat) (h : used ≤ limit) :
    (if next > limit then 0 else if next > limit - used then next else used + next) ≤ limit := by
  split
  · omega
  · split <;> omega

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions.Retained

structure State where
  base : Values
  pending : List Change
  cached : Option Values

inductive Action where
  | retain
  | release
  | append (group : List Change)
  | checkpoint

def step (s : State) : Action → State
  | .retain => {s with cached := some s.base}
  | .release => {s with cached := none}
  | .append group => {s with pending := s.pending ++ group}
  | .checkpoint => ⟨run s.base (grouped s.pending), [], none⟩

def logical (v : Values) : Action → Values
  | .append group => run v group
  | _ => v

def Valid (s : State) (v : Values) : Prop :=
  s.cached.getD s.base = s.base ∧ run s.base s.pending = v

theorem preserve (s : State) (v : Values) (h : Valid s v) (a : Action) :
    Valid (step s a) (logical v a) := by
  obtain ⟨cache, rfl⟩ := h
  cases a with
  | append group => exact ⟨cache, List.foldl_append⟩
  | checkpoint => exact ⟨rfl, grouped_eq s.base s.pending⟩
  | retain | release => exact ⟨rfl,rfl⟩

theorem trace (start : Values) (events : List Action) (key : Nat) :
    let final := events.foldl step ⟨start, [], none⟩
    (overlayAt key final.pending).getD (final.cached.getD final.base key) =
      events.foldl logical start key := by
  have inv (es : List Action) (s : State) (v : Values) (h : Valid s v) :
      Valid (es.foldl step s) (es.foldl logical v) := by
    induction es generalizing s v with
    | nil => exact h
    | cons a rest ih => exact ih _ _ (preserve s v h a)
  intro final
  have h : Valid final (events.foldl logical start) := inv events _ _ ⟨rfl,rfl⟩
  rw [h.1, overlayRun, h.2]

def logicalOnly : Action → Bool
  | .append _ => true
  | _ => false

theorem withoutCache (events : List Action) (start : Values) :
    events.foldl logical start = (events.filter logicalOnly).foldl logical start := by
  induction events generalizing start with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | append g => exact ih (run start g)
    | retain | release | checkpoint => exact ih start

theorem independent (start : Values) (a b : List Action) (k : Nat)
    (h : a.filter logicalOnly = b.filter logicalOnly) :
    let read := fun (s : State) => (overlayAt k s.pending).getD (s.cached.getD s.base k)
    read (a.foldl step ⟨start, [], none⟩) = read (b.foldl step ⟨start, [], none⟩) := by
  have eq : a.foldl logical start = b.foldl logical start := by
    rw [withoutCache a start, withoutCache b start, h]
  exact (trace start a k).trans ((congrFun eq k).trans (trace start b k).symm)

end PersistCollections.BPlusTree.Cow.Sessions.Retained

namespace PersistCollections.BPlusTree.Cow.Sessions

variable {A R : Type}

theorem stagedPrefix (f : Option String → A → String × R) (s : Values)
    (xs : List (Nat × A)) (pending : List Change) (n : Nat) :
    ((stageUpdates f s pending xs).1.take (pending.length + n),
     (stageUpdates f s pending xs).2.take n) = stageUpdates f s pending (xs.take n) := by
  induction xs generalizing pending n with
  | nil => simp [stageUpdates, List.take_of_length_le (Nat.le_add_right pending.length n)]
  | cons x xs ih =>
    rcases x with ⟨k,a⟩
    let v := f ((overlayAt k pending).getD (s k)) a
    let next := pending ++ [(k, some v.1)]
    cases n with
    | zero =>
      have h := congrArg Prod.fst (ih next 0)
      simp [stageUpdates] at h
      have t := congrArg (List.take pending.length) h
      simp [next, List.take_take] at t
      simpa [stageUpdates, v] using t
    | succ n =>
      have h := ih next n
      simp only [next, List.length_append, List.length_singleton, Nat.add_right_comm pending.length 1 n] at h
      simpa [stageUpdates, v, Nat.add_assoc] using
        congrArg (fun p : List Change × List R => (p.1, v.2 :: p.2)) h

theorem redoUpdatesPrefix (f : Option String → A → String × R) (s : Values)
    (prior : List Change) (xs : List (Nat × A)) (n : Nat)
    (published retired : Bool) (order : retired = true → published = true) :
    let staged := stageUpdates f (run s prior) [] xs
    let base := if published then run s (grouped prior) else s
    let surviving := if retired then [] else prior
    (run base (surviving ++ staged.1.take n), staged.2.take n) =
      updateSerial f (run s prior) (xs.take n) := by
  dsimp only
  rw [redoGroupPrefix s prior _ n published retired order]
  have h := groupedUpdates f (run s prior) [] (xs.take n)
  rw [← stagedPrefix f (run s prior) xs [] n] at h
  dsimp only at h
  rw [grouped_eq] at h
  simpa [run] using h

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

theorem pipelineUpdatesPrefix {A R : Type} (f : Option String → A → String × R)
    (s : Values) (sealed active : List Change) (xs : List (Nat × A)) (n : Nat)
    (published removed spare : Bool)
    (commit : removed = true → published = true)
    (barrier : spare = true → removed = true) :
    let staged := stageUpdates f (run s (sealed ++ active)) [] xs
    let live := active ++ staged.1.take n
    let base := if published then run s (grouped sealed) else s
    let recovered := if spare then run base (grouped live)
                     else run base ((if removed then [] else sealed) ++ live)
    (recovered, staged.2.take n) = updateSerial f (run s (sealed ++ active)) (xs.take n) := by
  let staged := stageUpdates f (run s (sealed ++ active)) [] xs
  have h := pipelineGroupPrefix s sealed active staged.1 [] n published removed spare commit barrier
  have eq := groupedUpdates f (run s (sealed ++ active)) [] (xs.take n)
  rw [← stagedPrefix f (run s (sealed ++ active)) xs [] n] at eq
  dsimp only at eq
  rw [grouped_eq] at eq
  exact (congrArg (fun v => (v, staged.2.take n)) h).trans (by simpa [run, staged] using eq)

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection

-- A live reader hands its protection to a reader pinned at a later version.
-- Between handoffs, a busy worker can merge requests or skip any number of
-- sweeps. Only an actual sweep needs a fresh view of the pins and chain.
inductive Rolling : Nat → List Segment → List Segment → Prop where
  | start (b log) : Rolling b log log
  | publish {b full kept} (prev : Rolling b full kept) (fresh : List Segment) :
      Rolling b (full ++ fresh) (kept ++ fresh)
  | skip {b full kept} (prev : Rolling b full kept) : Rolling b full kept
  | handoff {b next full kept} (prev : Rolling b full kept) (later : b ≤ next) :
      Rolling next full kept
  | sweep {b full kept} (prev : Rolling b full kept)
      (mode : Strategy) (now : Nat) (pins chain : List Nat) (extra : Nat → Bool)
      (sorted : chain.Pairwise (· > ·)) (live : b ∈ pins)
      (complete : ∀ x ∈ kept, b ≤ x.base → x.base ∈ chain) :
      Rolling b full (collect mode now pins chain extra kept)

theorem rolling_safe {b : Nat} {full kept : List Segment} (h : Rolling b full kept)
    (reader : Nat) (later : b ≤ reader) : needed reader kept = needed reader full := by
  induction h with
  | start => rfl
  | publish _ _ ih =>
    simp only [needed, List.filter_append] at *
    rw [ih later]
  | skip _ ih => exact ih later
  | handoff _ le ih => exact ih (Nat.le_trans le later)
  | @sweep b full kept _ mode now pins chain extra sorted live complete ih =>
    have narrow (log : List Segment) : needed reader (needed b log) = needed reader log := by
      unfold needed
      rw [List.filter_filter]
      apply List.filter_congr
      intro x _
      by_cases h : reader ≤ x.base
      · simp [h, Nat.le_trans later h]
      · simp [h]
    rw [← narrow (collect mode now pins chain extra kept),
        safe mode now b pins chain extra kept sorted live complete, narrow, ih later]

theorem rolling_iff_scan {b : Nat} {full kept : List Segment} (h : Rolling b full kept)
    (reader : Nat) (later : b ≤ reader) (s : Values) (t : Trace) (q : Query t) :
    HistoryValid s (((needed reader kept).filter (intersects q)).map Segment.rows) t ↔
    Valid s (current s ((needed reader full).map Segment.rows)) t := by
  rw [rolling_safe h reader later]
  exact adaptive_iff_scan (.start _) s t q

end PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection

namespace PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection

-- Only the scheduling counter is carried across calls. Actual deletion
-- still requires the current chain and live pins in Rolling.sweep.
def gateNext (limit batch remaining : Nat) (wake : Bool) (result : Option Nat) : Nat :=
  if !wake && remaining != 0 then remaining - 1 else
    match result with
    | none => 0
    | some n => if n < batch then limit else 0

theorem gateBound (limit batch remaining : Nat) (wake : Bool) (result : Option Nat)
    (bounded : remaining ≤ limit) :
    gateNext limit batch remaining wake result ≤ limit := by
  unfold gateNext
  split
  · omega
  · cases result <;> simp
    split <;> omega

theorem gateRetry (limit batch remaining : Nat) :
    gateNext limit batch remaining true none = 0 ∧
    gateNext limit batch 0 false none = 0 ∧
    gateNext limit batch remaining true (some batch) = 0 := by
  simp [gateNext]

theorem gateSkips (limit batch n : Nat) (result : Option Nat) :
    gateNext limit batch (n+1) false result = n := by
  simp [gateNext]

theorem gateDelaySafe {b : Nat} {full kept : List Segment}
    (live : Rolling b full kept) (limit remaining n : Nat)
    (bound : remaining ≤ limit) (ticks : Skips remaining n) :
    n ≤ limit ∧ needed b kept = needed b full := by
  have eq : n = remaining := by
    clear bound
    induction ticks with
    | due => rfl
    | wait _ ih => exact congrArg Nat.succ ih
  exact ⟨eq ▸ bound, rolling_safe live b (Nat.le_refl _)⟩


-- Count initial deferrals until the first sweep. A missing release
-- notification cannot prevent an attempt if the caller keeps ticking.
def deferrals (limit batch : Nat) : Nat → List Bool → Nat
  | _, [] => 0
  | 0, _ :: _ => 0
  | _ + 1, true :: _ => 0
  | n + 1, false :: rest =>
    1 + deferrals limit batch (gateNext limit batch (n + 1) false none) rest

theorem gateWake (limit batch remaining : Nat) (result : Option Nat) (rest : List Bool) :
    gateNext limit batch remaining true result = gateNext limit batch 0 false result ∧
    deferrals limit batch remaining (true :: rest) = 0 := by
  cases remaining <;> simp [gateNext, deferrals]

theorem gateProgress (limit batch remaining : Nat) (signals : List Bool)
    (bounded : remaining ≤ limit) (enough : limit < signals.length) :
    deferrals limit batch remaining signals ≤ limit ∧
    deferrals limit batch remaining signals < signals.length := by
  have short : deferrals limit batch remaining signals ≤ remaining := by
    clear enough bounded
    induction signals generalizing remaining with
    | nil => simp [deferrals]
    | cons wake rest ih =>
      cases remaining with
      | zero => simp [deferrals]
      | succ n =>
        cases wake with
        | true => simp [deferrals]
        | false =>
          rw [deferrals, gateSkips]
          have h := ih n
          omega
  omega

end PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection

namespace PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection

-- The footer has been validated and the index length decoded. The inline
-- span includes the footer, whereas the external file stops after the index.
def inlineRead (arena : List UInt8) (stop span index : Nat) :=
  ((arena.drop (stop - span)).take (stop - 52 - index - (stop - span)),
   (arena.drop (stop - 52 - index)).take index)

theorem inlineBounds (previous start payload index : Nat) (before : previous < start)
    (nonempty : 0 < payload) :
    let span := payload + index + 52
    let stop := start + span
    previous < stop - span ∧ stop - span < stop - 52 - index ∧
    stop - 52 - index + index = stop - 52 ∧ stop - 52 - index - (stop - span) = payload := by
  dsimp
  omega

theorem inlineExact (prior payload index footer suffix : List UInt8)
    (size : footer.length = 52) :
    let span := payload.length + index.length + footer.length
    inlineRead (prior ++ payload ++ index ++ footer ++ suffix)
      (prior.length + span) span index.length = (payload, index) := by
  dsimp only [inlineRead]
  rw [size]
  have off : prior.length + (payload.length + index.length + 52) - 52 - index.length =
      prior.length + payload.length := by omega
  rw [off, Nat.add_sub_cancel, Nat.add_sub_cancel_left]
  simp only [List.append_assoc, List.drop_left, List.take_left, ← List.drop_drop]

theorem inlineTail (prior appended : List UInt8) (cut : Nat) :
    (prior ++ appended.take cut).take prior.length = prior := by simp

-- A codec round-trip is required only for valid, complete entries. Layout
-- selection can vary per entry without changing the validation trace.
def placed (encode : Segment → List UInt8 × List UInt8)
    (decode : List UInt8 × List UInt8 → Segment)
    (inside : Segment → Bool) (prior footer : List UInt8) (seg : Segment) : Segment :=
  let bytes := encode seg
  let span := bytes.1.length + bytes.2.length + 52
  decode (if inside seg then inlineRead (prior ++ bytes.1 ++ bytes.2 ++ footer)
    (prior.length + span) span bytes.2.length else bytes)

theorem inlineRolling (encode : Segment → List UInt8 × List UInt8)
    (decode : List UInt8 × List UInt8 → Segment)
    (roundtrip : ∀ x, decode (encode x) = x) (inside : Segment → Bool)
    (prior footer : List UInt8) (size : footer.length = 52)
    {b : Nat} {full kept : List Segment} (h : Rolling b full kept)
    (s : Values) (t : Trace) (q : Query t) :
    HistoryValid s (((needed b (kept.map (placed encode decode inside prior footer))).filter
      (intersects q)).map Segment.rows) t ↔
    Valid s (current s ((needed b full).map Segment.rows)) t := by
  have eq : placed encode decode inside prior footer = id := by
    funext seg
    have read := inlineExact prior (encode seg).1 (encode seg).2 footer [] size
    simp only [List.append_nil, size] at read
    simp only [placed, read, ite_self, roundtrip, id]
  rw [eq, List.map_id]
  exact rolling_iff_scan h b (Nat.le_refl _) s t q

end PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection

namespace PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection
theorem inlineReplay (encode : Segment → List UInt8 × List UInt8)
    (decode : List UInt8 × List UInt8 → Segment)
    (roundtrip : ∀ x, decode (encode x) = x) (inside : Segment → Bool)
    (prior footer : List UInt8) (size : footer.length = 52)
    {b : Nat} {full kept : List Segment} (h : Rolling b full kept)
    (s : Values) (p : Program) (q : Query (execute s p))
    (ok : HistoryValid s (((needed b (kept.map (placed encode decode inside prior footer))).filter
      (intersects q)).map Segment.rows) (execute s p)) :
    execute s p = execute (current s ((needed b full).map Segment.rows)) p :=
  replay _ _ _ ((inlineRolling encode decode roundtrip inside prior footer size h s _ q).mp ok)

end PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection

namespace PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection
variable {A R : Type}

-- Record each published group once. Replies include intermediate same-key values.
def publications (f : Option String → A → String × R) (s : Values) :
    List (List (Nat × A)) → List (List Change) × List R
  | [] => ([], [])
  | xs :: rest =>
    let stage := stageUpdates f s [] xs
    let rows := grouped stage.1
    let tail := publications f (run s rows) rest
    (rows :: tail.1, stage.2 ++ tail.2)

theorem publicationSerial (f : Option String → A → String × R) (s : Values)
    (groups : List (List (Nat × A))) :
    (current s (publications f s groups).1, (publications f s groups).2) =
      updateSerial f s groups.flatten := by
  have append (xs ys : List (Nat × A)) (v : Values) :
      updateSerial f v (xs ++ ys) =
        ((updateSerial f (updateSerial f v xs).1 ys).1,
         (updateSerial f v xs).2 ++ (updateSerial f (updateSerial f v xs).1 ys).2) := by
    induction xs generalizing v with
    | nil => simp [updateSerial]
    | cons x xs ih => simp [updateSerial, ih]
  induction groups generalizing s with
  | nil => rfl
  | cons xs rest ih =>
    have eq := groupedUpdates f s [] xs
    change (_, _) = updateSerial f s xs at eq
    simp only [List.flatten_cons, append, ← eq, publications, current]
    rw [← ih]

theorem inlinePublication (encode : Segment → List UInt8 × List UInt8)
    (decode : List UInt8 × List UInt8 → Segment)
    (roundtrip : ∀ x, decode (encode x) = x) (inside : Segment → Bool)
    (prior footer : List UInt8) (size : footer.length = 52)
    {b : Nat} {full kept : List Segment} (h : Rolling b full kept)
    (s : Values) (f : Option String → A → String × R) (groups : List (List (Nat × A)))
    (log : (needed b full).map Segment.rows = (publications f s groups).1)
    (p : Program) (q : Query (execute s p))
    (ok : HistoryValid s (((needed b (kept.map (placed encode decode inside prior footer))).filter
      (intersects q)).map Segment.rows) (execute s p)) :
    execute s p = execute (updateSerial f s groups.flatten).1 p ∧
      (publications f s groups).2 = (updateSerial f s groups.flatten).2 := by
  have eq := inlineReplay encode decode roundtrip inside prior footer size h s p q ok
  rw [log] at eq
  rw [← publicationSerial]
  exact ⟨eq, rfl⟩

end PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection

namespace PersistCollections.BPlusTree.Cow.Sessions.MVCC

-- Only accepted requests enter the certificate. Every snapshot was
-- validated against the same locked root, not a materialized prefix.
inductive Certified (root : Values) : List Change → List Program → List Change → Prop where
  | nil (prior) : Certified root prior [] prior
  | step (base : Values) (prior final : List Change) (p : Program) (ps : List Program)
      (checked : Valid base root (execute base p))
      (clear : ∀ e ∈ prior, ¬ touches (execute base p) e.1)
      (tail : Certified root (prior ++ (execute base p).edits) ps final) :
      Certified root prior (p :: ps) final

theorem certifiedHistory {root : Values} {prior final : List Change} {ps : List Program}
    (h : Certified root prior ps final) :
    History (run root prior) ps (run root final) := by
  induction h with
  | nil => exact .nil _
  | step base prior final p ps checked clear tail ih =>
    apply History.step base
    · apply (valid_iff _ _ _).mpr
      intro k hit
      have skip (s : Values) (es : List Change) (sep : ∀ e ∈ es, k ≠ e.1) :
          run s es k = s k := by
        induction es generalizing s with
        | nil => rfl
        | cons e es rest =>
          change run (put s e) es k = s k
          rw [rest _ (fun x hx => sep x (by simp [hx]))]
          simp [put, sep e (by simp)]
      rw [skip root prior (fun e he eq => clear e he (eq ▸ hit))]
      exact (valid_iff _ _ _).mp checked k hit
    · rw [grouped_eq]
      simpa only [run, List.foldl_append] using ih

theorem certifiedSerial {root : Values} {final : List Change} {ps : List Program}
    (h : Certified root [] ps final) :
    run root (grouped final) = sequential root ps := by
  rw [grouped_eq]
  exact serializable (certifiedHistory h)

end PersistCollections.BPlusTree.Cow.Sessions.MVCC

namespace PersistCollections.BPlusTree.Cow.Sessions.MVCC

-- One step includes accepted programs only. A rejected request can reappear
-- as a fresh program in a later batch, never as an edit of this batch.
inductive CertifiedBatches : Values → List (List Program) → Values → Prop where
  | nil (s) : CertifiedBatches s [] s
  | step {root final edits ps rest}
      (group : Certified root [] ps edits)
      (tail : CertifiedBatches (run root (grouped edits)) rest final) :
      CertifiedBatches root (ps :: rest) final

theorem batchesSerial {s final : Values} {groups : List (List Program)}
    (h : CertifiedBatches s groups final) :
    final = sequential s groups.flatten := by
  have append (v : Values) (xs ys : List Program) :
      sequential v (xs ++ ys) = sequential (sequential v xs) ys := by
    induction xs generalizing v with
    | nil => rfl
    | cons p ps ih => simp only [List.cons_append, sequential, ih]
  induction h with
  | nil => rfl
  | step group _ ih => rw [ih, certifiedSerial group, List.flatten_cons, append]

-- For an already rejected request, moving its notification across a local
-- publication (including a failed attempt) cannot change its decision.
inductive Decision where
  | retry | confirmed | unknown

def outcome (accepted published : Bool) : Decision :=
  if accepted then (if published then .confirmed else .unknown) else .retry

theorem rejectedRetry (published : Bool) : outcome false published = .retry := rfl

theorem confirmedOnly (accepted published : Bool) :
    outcome accepted published = .confirmed ↔ accepted = true ∧ published = true := by
  cases accepted <;> cases published <;> simp [outcome]

end PersistCollections.BPlusTree.Cow.Sessions.MVCC

namespace PersistCollections.BPlusTree.Cow.Sessions.MVCC

-- Coalescing and ordering preserve pending keys, including deletion markers.
theorem pendingKeys (xs : List Change) (k : Nat) :
    k ∈ (grouped xs).map Prod.fst ↔ k ∈ xs.map Prod.fst := by
  unfold grouped
  rw [((List.mergeSort_perm (lastWrites xs) _).map Prod.fst).mem_iff]
  induction xs with
  | nil => simp [lastWrites]
  | cons x xs ih =>
    rw [lastWrites]
    split
    · rename_i later
      rw [ih, List.map_cons, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun eq => eq.symm ▸ later) id⟩
    · simp only [List.map_cons, List.mem_cons, ih]

def rangeHit (keys : List Nat) (t : Trace) : Bool :=
  t.reads.any (fun q => keys.any (fun k => decide (q.1 ≤ k ∧ k ≤ q.2.1))) ||
  t.edits.any (fun e => keys.contains e.1)

theorem rangeHitExact (xs : List Change) (t : Trace) :
    rangeHit ((grouped xs).map Prod.fst) t = true ↔ ∃ e ∈ xs, touches t e.1 := by
  simp only [rangeHit, Bool.or_eq_true, List.any_eq_true, List.contains_iff_mem,
    pendingKeys, decide_eq_true_eq]
  constructor
  · rintro (⟨q,hq,k,hk,bounds⟩ | ⟨w,hw,hk⟩)
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hk
      exact ⟨e,he,Or.inl ⟨q,hq,bounds⟩⟩
    · obtain ⟨e,he,eq⟩ := List.mem_map.mp hk
      exact ⟨e,he,Or.inr ⟨w,hw,eq.symm⟩⟩
  · rintro ⟨e,he,(⟨q,hq,bounds⟩ | ⟨w,hw,eq⟩)⟩
    · exact Or.inl ⟨q,hq,e.1,List.mem_map.mpr ⟨e,he,rfl⟩,bounds⟩
    · exact Or.inr ⟨w,hw,List.mem_map.mpr ⟨e,he,eq.symm⟩⟩

theorem certifyIntervals {root base : Values} {prior final : List Change}
    {p : Program} {ps : List Program}
    (checked : Valid base root (execute base p))
    (clear : rangeHit ((grouped prior).map Prod.fst) (execute base p) = false)
    (tail : Certified root (prior ++ (execute base p).edits) ps final) :
    Certified root prior (p :: ps) final := by
  apply Certified.step base prior final p ps checked _ tail
  intro e he hit
  have yes := (rangeHitExact prior _).mpr ⟨e,he,hit⟩
  simp [clear] at yes

end PersistCollections.BPlusTree.Cow.Sessions.MVCC

namespace PersistCollections.BPlusTree.Cow.Sessions.MVCC
variable {A R : Type}

structure RangeCommand (A : Type) where
  lo : Nat
  hi : Nat
  key : Nat
  inside : lo ≤ key ∧ key ≤ hi
  arg : A

-- The transformation sees a restricted partial map, not the entire state.
def rangeSerial (f : Nat → Values → A → String × R) (s : Values) :
    List (RangeCommand A) → Values × List R
  | [] => (s, [])
  | q :: qs =>
    let v := f q.key (observe s q.lo q.hi) q.arg
    let tail := rangeSerial f (put s (q.key, some v.1)) qs
    (tail.1, v.2 :: tail.2)

def rangeStage (f : Nat → Values → A → String × R) (s : Values) :
    List Change → List (RangeCommand A) → List Change × List R
  | pending, [] => (pending, [])
  | pending, q :: qs =>
    let view := fun k => (overlayAt k pending).getD (s k)
    let v := f q.key (observe view q.lo q.hi) q.arg
    let tail := rangeStage f s (pending ++ [(q.key, some v.1)]) qs
    (tail.1, v.2 :: tail.2)

theorem orderedRanges (f : Nat → Values → A → String × R) (s : Values)
    (pending : List Change) (qs : List (RangeCommand A)) :
    let staged := rangeStage f s pending qs
    (run s (grouped staged.1), staged.2) = rangeSerial f (run s pending) qs := by
  induction qs generalizing pending with
  | nil => simp [rangeStage, grouped_eq, rangeSerial]
  | cons q qs ih =>
    let v := f q.key (observe (run s pending) q.lo q.hi) q.arg
    have step (e : Change) : run s (pending ++ [e]) = put (run s pending) e := by
      simp [run]
    have tail := ih (pending ++ [(q.key, some v.1)])
    rw [step] at tail
    simp only [rangeStage, overlayRun, rangeSerial]
    exact congrArg (fun p : Values × List R => (p.1, v.2 :: p.2)) tail

def rangeBatches (f : Nat → Values → A → String × R) (s : Values) :
    List (List (RangeCommand A)) → Values × List R
  | [] => (s, [])
  | qs :: rest =>
    let first := rangeStage f s [] qs
    let tail := rangeBatches f (run s (grouped first.1)) rest
    (tail.1, first.2 ++ tail.2)

theorem rangeBatchesSerial (f : Nat → Values → A → String × R) (s : Values)
    (gs : List (List (RangeCommand A))) :
    rangeBatches f s gs = rangeSerial f s gs.flatten := by
  have append (xs ys : List (RangeCommand A)) (v : Values) :
      rangeSerial f v (xs ++ ys) =
        ((rangeSerial f (rangeSerial f v xs).1 ys).1,
         (rangeSerial f v xs).2 ++ (rangeSerial f (rangeSerial f v xs).1 ys).2) := by
    induction xs generalizing v with
    | nil => simp [rangeSerial]
    | cons x xs ih => simp [rangeSerial, ih]
  induction gs generalizing s with
  | nil => rfl
  | cons qs rest ih =>
    have eq := orderedRanges f s [] qs
    change (_, _) = rangeSerial f s qs at eq
    simp only [List.flatten_cons, append, ← eq, rangeBatches, ih]

end PersistCollections.BPlusTree.Cow.Sessions.MVCC

namespace PersistCollections.BPlusTree.Cow.Sessions.Overlay
abbrev Sorted (xs : List Change) := xs.Pairwise (fun x y => x.1 < y.1)

-- Keep deletion markers until emission, so the update semantics are explicit.
def merge : List Change → List Change → List Change
  | [], ds => ds
  | x::xs, [] => x::xs
  | x::xs, d::ds =>
    if x.1 < d.1 then x :: merge xs (d::ds)
    else if d.1 < x.1 then d :: merge (x::xs) ds
    else d :: merge xs ds
termination_by b d => b.length + d.length

theorem ahead (s : Values) (xs : List Change) (d : Change)
    (lt : ∀ x ∈ xs, d.1 < x.1) :
    run (put s d) xs = put (run s xs) d := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [run, List.foldl_cons]
    rw [commute s d x (Nat.ne_of_lt (lt x (by simp)))]
    exact ih _ (fun y hy => lt y (by simp [hy]))

theorem mergeRun (s : Values) (b ds : List Change) (hb : Sorted b) :
    run s (merge b ds) = run (run s b) ds := by
  induction b, ds using merge.induct generalizing s with
  | case1 => rw [merge]; rfl
  | case2 => rw [merge]; rfl
  | case3 x xs d ds h ih =>
    rw [merge]
    simp only [h, ↓reduceIte]
    exact ih (put s x) (List.pairwise_cons.mp hb).2
  | case4 x xs d ds h lt ih =>
    have lower : ∀ y ∈ x::xs, d.1 < y.1 := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl|mem
      · exact lt
      · exact Nat.lt_trans lt ((List.pairwise_cons.mp hb).1 y mem)
    rw [merge]
    simp only [h,lt, ↓reduceIte]
    change run (put s d) _ = run (put (run s (x::xs)) d) ds
    rw [ih _ hb, ahead _ _ _ lower]
  | case5 x xs d ds h h' ih =>
    have eq : d.1 = x.1 := by omega
    have lower : ∀ y ∈ xs, d.1 < y.1 := eq ▸ (List.pairwise_cons.mp hb).1
    have overwrite : put (put s x) d = put s d := by
      funext k
      simp only [put, eq]
      split <;> rfl
    rw [merge]
    simp only [h,h', ↓reduceIte]
    change run (put s d) _ = run (put (run (put s x) xs) d) ds
    rw [ih _ (List.pairwise_cons.mp hb).2, ← ahead _ _ _ lower, overwrite]

theorem member (b ds : List Change) (e : Change) (h : e ∈ merge b ds) :
    e ∈ b ∨ e ∈ ds := by
  induction b, ds using merge.induct <;> rw [merge] at h <;> try simp only [*, ↓reduceIte] at h
  all_goals try simp only [List.mem_cons] at *
  · exact Or.inr h
  · exact Or.inl h
  · rename_i ih
    exact h.elim (fun a => .inl (.inl a)) (fun a => (ih a).imp Or.inr id)
  · rename_i ih
    exact h.elim (fun a => .inr (.inl a)) (fun a => (ih a).imp id Or.inr)
  · rename_i ih
    exact h.elim (fun a => .inr (.inl a)) (fun a => (ih a).imp Or.inr Or.inr)

theorem ordered (b ds : List Change) (hb : Sorted b) (hd : Sorted ds) :
    Sorted (merge b ds) := by
  induction b, ds using merge.induct with
  | case1 => rw [merge]; exact hd
  | case2 => rw [merge]; exact hb
  | case3 x xs d ds h ih =>
    rw [merge]
    simp only [h, ↓reduceIte]
    refine List.pairwise_cons.mpr ⟨?_,ih (List.pairwise_cons.mp hb).2 hd⟩
    intro e he
    rcases member _ _ _ he with mem|mem
    · exact (List.pairwise_cons.mp hb).1 e mem
    rcases List.mem_cons.mp mem with rfl|mem
    · exact h
    exact Nat.lt_trans h ((List.pairwise_cons.mp hd).1 e mem)
  | case4 x xs d ds h lt ih =>
    rw [merge]
    simp only [h,lt, ↓reduceIte]
    refine List.pairwise_cons.mpr ⟨?_,ih hb (List.pairwise_cons.mp hd).2⟩
    intro e he
    rcases member _ _ _ he with mem|mem
    · rcases List.mem_cons.mp mem with rfl|mem
      · exact lt
      exact Nat.lt_trans lt ((List.pairwise_cons.mp hb).1 e mem)
    exact (List.pairwise_cons.mp hd).1 e mem
  | case5 x xs d ds h h' ih =>
    rw [merge]
    simp only [h,h', ↓reduceIte]
    refine List.pairwise_cons.mpr ⟨?_,ih (List.pairwise_cons.mp hb).2 (List.pairwise_cons.mp hd).2⟩
    intro e he
    rcases member _ _ _ he with mem|mem
    · exact Nat.lt_of_le_of_lt (Nat.le_of_not_gt h) ((List.pairwise_cons.mp hb).1 e mem)
    exact (List.pairwise_cons.mp hd).1 e mem

def emit (xs : List Change) := xs.filter (fun e => e.2.isSome)

theorem emitRun (xs : List Change) (s : Values) (ord : Sorted xs)
    (fresh : ∀ e ∈ xs, s e.1 = none) : run s (emit xs) = run s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨lt, tail⟩ := List.pairwise_cons.mp ord
    have step := ih (put s x) tail (by
      intro y hy
      simp [put, Nat.ne_of_gt (lt y hy), fresh y (by simp [hy])])
    unfold emit
    rw [List.filter_cons]
    split
    · exact step
    · rename_i del
      have skip : put s x = s := by
        funext k
        have empty : x.2 = none := by simpa using del
        by_cases eq : k = x.1 <;> simp [put,eq,empty,fresh x (by simp)]
      change run s (emit xs) = run (put s x) xs
      rw [skip] at step ⊢
      exact step

theorem rangeMerge (b ds : List Change) (hb : Sorted b) (hd : Sorted ds) :
    Sorted (emit (merge b ds)) ∧
    run (fun _ => none) (emit (merge b ds)) = run (run (fun _ => none) b) ds := by
  have ord := ordered b ds hb hd
  exact ⟨List.Pairwise.filter _ ord, (emitRun _ _ ord (by simp)).trans (mergeRun _ _ _ hb)⟩

end PersistCollections.BPlusTree.Cow.Sessions.Overlay

namespace PersistCollections.BPlusTree.Cow.Sessions.Overlay

-- The trace includes the invocation that failed. Tombstones never call out.
def deliver (accept : Change → Bool) : List Change → List Change
  | [] => []
  | x :: xs =>
    if x.2.isSome then x :: (if accept x then deliver accept xs else [])
    else deliver accept xs

def stream (accept : Change → Bool) : List Change → List Change → List Change
  | [], ds => deliver accept ds
  | x::xs, [] => deliver accept (x::xs)
  | x::xs, d::ds =>
    if x.1 < d.1 then
      if x.2.isSome then x :: (if accept x then stream accept xs (d::ds) else [])
      else stream accept xs (d::ds)
    else if d.1 < x.1 then
      if d.2.isSome then d :: (if accept d then stream accept (x::xs) ds else [])
      else stream accept (x::xs) ds
    else
      if d.2.isSome then d :: (if accept d then stream accept xs ds else [])
      else stream accept xs ds
termination_by b ds => b.length + ds.length

theorem streamExact (accept : Change → Bool) (b ds : List Change) :
    stream accept b ds = deliver accept (merge b ds) := by
  induction b, ds using merge.induct <;> rw [stream, merge] <;> simp only [*, ↓reduceIte, deliver]

theorem streamComplete (b ds : List Change) :
    stream (fun _ => true) b ds = emit (merge b ds) := by
  rw [streamExact]
  generalize merge b ds = xs
  induction xs with
  | nil => rfl
  | cons x xs ih => unfold emit at *; simp [deliver,List.filter_cons,ih]

theorem streamPrefix (accept : Change → Bool) (b ds : List Change) :
    (stream accept b ds).IsPrefix (emit (merge b ds)) := by
  rw [streamExact]
  generalize merge b ds = xs
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨rest,eq⟩ := ih
    unfold emit at *
    rw [deliver,List.filter_cons]
    split
    · split
      · exact ⟨rest,by simp [eq]⟩
      · exact ⟨_,rfl⟩
    · exact ⟨rest,eq⟩

theorem streamOrdered (accept : Change → Bool) (b ds : List Change)
    (hb : Sorted b) (hd : Sorted ds) : Sorted (stream accept b ds) :=
  (rangeMerge b ds hb hd).1.sublist (streamPrefix accept b ds).sublist

end PersistCollections.BPlusTree.Cow.Sessions.Overlay

namespace PersistCollections.BPlusTree.Cow.Sessions.Overlay
variable {Acc A R : Type}

-- Accumulate one row at a time, skipping tombstones. No commutativity.
def push (step : Acc → Change → Acc) (a : Acc) (e : Change) : Acc :=
  if e.2.isSome then step a e else a

def reduce (step : Acc → Change → Acc) (a : Acc) :
    List Change → List Change → Acc
  | [], ds => ds.foldl (push step) a
  | x::xs, [] => (x::xs).foldl (push step) a
  | x::xs, d::ds =>
    if x.1 < d.1 then reduce step (push step a x) xs (d::ds)
    else if d.1 < x.1 then reduce step (push step a d) (x::xs) ds
    else reduce step (push step a d) xs ds
termination_by b ds => b.length + ds.length

theorem foldStream (step : Acc → Change → Acc) (a : Acc) (b ds : List Change) :
    reduce step a b ds = (stream (fun _ => true) b ds).foldl step a := by
  have drain (xs : List Change) (v : Acc) :
      xs.foldl (push step) v = (emit xs).foldl step v := by
    induction xs generalizing v with
    | nil => rfl
    | cons x xs ih =>
      unfold emit at *
      rw [List.foldl_cons, ih, List.filter_cons]
      unfold push
      split <;> simp_all
  rw [streamComplete, ← drain]
  clear drain
  induction b, ds using merge.induct generalizing a <;> rw [reduce, merge] <;> simp only [*, ↓reduceIte,List.foldl_cons]

-- The physical interval representation is supplied by the range reader.
-- Compare with enumerating that same interval into a materialized vector.
theorem foldGroups (base edits : Values → List Change)
    (seed : Nat → A → Acc) (step : Acc → Change → Acc)
    (finish : Nat → Acc → A → String × R) (s : Values)
    (gs : List (List (MVCC.RangeCommand A))) :
    MVCC.rangeBatches (fun k v arg =>
      finish k (reduce step (seed k arg) (base v) (edits v)) arg) s gs =
    MVCC.rangeSerial (fun k v arg =>
      finish k ((emit (merge (base v) (edits v))).foldl step (seed k arg)) arg) s gs.flatten := by
  simp only [MVCC.rangeBatchesSerial, foldStream, streamComplete]

end PersistCollections.BPlusTree.Cow.Sessions.Overlay

namespace PersistCollections.BPlusTree.Cow.Sessions.Overlay
variable {α A Acc R : Type}

-- extra is limit - 1. The schedule specifies how many further commands
-- arrive before each deadline. An empty schedule drains one at a time.
def gather (extra : Nat) : List Nat → List α → List (List α)
  | [], xs => xs.map (fun x => [x])
  | _::_, [] => []
  | n::ns, x::xs =>
    let count := min n extra
    (x :: xs.take count) :: gather extra ns (xs.drop count)

theorem gatherFIFO (extra : Nat) (schedule : List Nat) (xs : List α) :
    (gather extra schedule xs).flatten = xs := by
  induction schedule generalizing xs with
  | nil => simp only [gather]; induction xs <;> simp_all
  | cons n ns ih => cases xs <;> simp [gather, ih]

theorem gatherBound (extra : Nat) (schedule : List Nat) (xs : List α) :
    ∀ g ∈ gather extra schedule xs, 0 < g.length ∧ g.length ≤ extra + 1 := by
  induction schedule generalizing xs with
  | nil => simp [gather]
  | cons n ns ih =>
    cases xs with
    | nil => simp [gather]
    | cons x xs =>
      intro g hg
      rw [gather] at hg
      rcases List.mem_cons.mp hg with rfl|tail
      · simp only [List.length_cons,List.length_take]; omega
      · exact ih _ _ tail

theorem gatherFoldSerial (base edits : Values → List Change)
    (seed : Nat → A → Acc) (step : Acc → Change → Acc)
    (finish : Nat → Acc → A → String × R) (s : Values)
    (extra : Nat) (schedule : List Nat) (xs : List (MVCC.RangeCommand A)) :
    MVCC.rangeBatches (fun k v arg =>
      finish k (reduce step (seed k arg) (base v) (edits v)) arg) s (gather extra schedule xs) =
    MVCC.rangeSerial (fun k v arg =>
      finish k ((emit (merge (base v) (edits v))).foldl step (seed k arg)) arg) s xs := by
  rw [foldGroups, gatherFIFO]

end PersistCollections.BPlusTree.Cow.Sessions.Overlay

namespace PersistCollections.BPlusTree.Cow.Sessions.MVCC
variable {A R S : Type}

structure DeltaSummary (S : Type) where
  scan : Values → S
  replace : S → Nat → Option String → String → S
  law : ∀ v k x, replace (scan v) k (v k) x = scan (put v (k, some x))

abbrev IntervalCache (S : Type) := Option (Nat × Nat × S)

def cacheExact (d : DeltaSummary S) (s : Values) (c : IntervalCache S) : Prop :=
  ∀ lo hi v, c = some (lo, hi, v) → v = d.scan (observe s lo hi)

def reuse (d : DeltaSummary S) (s : Values) (c : IntervalCache S) (lo hi : Nat) : S :=
  match c with
  | some (a,b,v) => if a = lo ∧ b = hi then v else d.scan (observe s lo hi)
  | none => d.scan (observe s lo hi)

def incrementalRange (d : DeltaSummary S)
    (f : Nat → Option String → S → A → String × R) (s : Values)
    (c : IntervalCache S) : List (RangeCommand A) → Values × List R
  | [] => (s, [])
  | q :: qs =>
    let sum := reuse d s c q.lo q.hi
    let v := f q.key (s q.key) sum q.arg
    let next := d.replace sum q.key (s q.key) v.1
    let tail := incrementalRange d f (put s (q.key, some v.1)) (some (q.lo,q.hi,next)) qs
    (tail.1,v.2 :: tail.2)

theorem incrementalRangeExact (d : DeltaSummary S)
    (f : Nat → Option String → S → A → String × R) (s : Values)
    (c : IntervalCache S) (ok : cacheExact d s c) (qs : List (RangeCommand A)) :
    incrementalRange d f s c qs = rangeSerial (fun k v => f k (v k) (d.scan v)) s qs := by
  induction qs generalizing s c with
  | nil => rfl
  | cons q qs ih =>
    have hit : reuse d s c q.lo q.hi = d.scan (observe s q.lo q.hi) := by
      cases c with
      | none => rfl
      | some e =>
        obtain ⟨a,b,v⟩ := e
        simp only [reuse]
        split
        · obtain ⟨rfl,rfl⟩ := ‹a = q.lo ∧ b = q.hi›
          exact ok _ _ _ rfl
        · rfl
    have old : observe s q.lo q.hi q.key = s q.key := by simp [observe,q.inside.1,q.inside.2]
    have next (x : String) :
        cacheExact d (put s (q.key,some x))
          (some (q.lo,q.hi,d.replace (d.scan (observe s q.lo q.hi)) q.key (s q.key) x)) := by
      intro lo hi v eq
      cases eq
      have same : put (observe s q.lo q.hi) (q.key,some x) =
          observe (put s (q.key,some x)) q.lo q.hi := by
        funext k
        by_cases h : k = q.key <;> simp [put,observe,h,q.inside.1,q.inside.2]
      rw [← old,d.law,same]
    simp only [incrementalRange,rangeSerial,hit,old,ih _ _ (next _)]

theorem summaryGroup (d : DeltaSummary S)
    (f : Nat → Option String → S → A → String × R) (s : Values)
    (qs : List (RangeCommand A)) :
    incrementalRange d f s none qs =
    rangeBatches (fun k v => f k (v k) (d.scan v)) s [qs] := by
  rw [rangeBatchesSerial]
  simpa using incrementalRangeExact d f s none (by simp [cacheExact]) qs

end PersistCollections.BPlusTree.Cow.Sessions.MVCC

namespace PersistCollections.BPlusTree.Cow.Sessions.MVCC
variable {A R S : Type}

-- Decisions can come from noisy or stale timing samples. Only the plan,
-- never cached values, crosses the publication boundary.
def plannedRanges (d : DeltaSummary S)
    (f : Nat → Option String → S → A → String × R) (s : Values) :
    List (Bool × List (RangeCommand A)) → Values × List R
  | [] => (s, [])
  | (incremental,qs) :: rest =>
    let group := if incremental then incrementalRange d f s none qs else
      rangeSerial (fun k v => f k (v k) (d.scan v)) s qs
    let tail := plannedRanges d f group.1 rest
    (tail.1,group.2 ++ tail.2)

theorem plannedSerial (d : DeltaSummary S)
    (f : Nat → Option String → S → A → String × R) (s : Values)
    (plans : List (Bool × List (RangeCommand A))) :
    plannedRanges d f s plans =
      rangeSerial (fun k v => f k (v k) (d.scan v)) s (plans.map Prod.snd).flatten := by
  let ref := fun k (v : Values) => f k (v k) (d.scan v)
  have append (v : Values) (xs ys : List (RangeCommand A)) :
      rangeSerial ref v (xs ++ ys) =
        ((rangeSerial ref (rangeSerial ref v xs).1 ys).1,
         (rangeSerial ref v xs).2 ++ (rangeSerial ref (rangeSerial ref v xs).1 ys).2) := by
    induction xs generalizing v with
    | nil => simp [rangeSerial]
    | cons x xs ih => simp [rangeSerial, ih]
  induction plans generalizing s with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨mode,qs⟩
    have eq := incrementalRangeExact d f s none (by simp [cacheExact]) qs
    simp only [plannedRanges, eq, ite_self, ih, List.map_cons, List.flatten_cons]
    exact (append _ _ _).symm

end PersistCollections.BPlusTree.Cow.Sessions.MVCC

namespace PersistCollections.BPlusTree.Cow.Sessions.MVCC
variable {A R S : Type}

def adjacentReuse : List (RangeCommand A) → Bool
  | [] | [_] => false
  | x :: y :: rest =>
    (x.lo == y.lo && x.hi == y.hi) || adjacentReuse (y :: rest)

def intervalMiss (c : IntervalCache S) (q : RangeCommand A) : Prop :=
  ∀ a b v, c = some (a,b,v) → ¬ (a = q.lo ∧ b = q.hi)

theorem noIntervalHits (qs : List (RangeCommand A)) (cold : adjacentReuse qs = false)
    (c : IntervalCache S) (start : ∀ q, qs.head? = some q → intervalMiss c q)
    (v : RangeCommand A → S) :
    ∀ left q right, qs = left ++ q::right →
      intervalMiss (left.getLast?.map (fun p => (p.lo,p.hi,v p)) |>.orElse
        (fun _ => if left.isEmpty then c else none)) q := by
  intro left q right eq
  subst qs
  cases left with
  | nil => simpa using start q rfl
  | cons x xs =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    clear start
    induction xs generalizing x with
    | nil =>
      simp [adjacentReuse] at cold
      simp [intervalMiss,Option.orElse]
      omega
    | cons y ys ih =>
      change adjacentReuse (x :: y :: (ys ++ q::right)) = false at cold
      rw [adjacentReuse, Bool.or_eq_false_iff] at cold
      exact ih y cold.2

theorem chooseByReuse (d : DeltaSummary S)
    (f : Nat → Option String → S → A → String × R) (s : Values)
    (plans : List (Bool × List (RangeCommand A))) :
    plannedRanges d f s (plans.map (fun p => (p.1 && adjacentReuse p.2, p.2))) =
    plannedRanges d f s plans := by
  rw [plannedSerial, plannedSerial, List.map_map]
  rfl

end PersistCollections.BPlusTree.Cow.Sessions.MVCC

namespace PersistCollections.BPlusTree.Cow.Sessions.MVCC
variable {S : Type} {d : DeltaSummary S}

/-- Disjoint partitions can be combined and either known fringe removed. -/
structure SlidingLaw (d : DeltaSummary S) where
  add : S → S → S
  sub : S → S → S
  cancel : ∀ x y, sub (add x y) y = x
  partition : ∀ (v : Values) (p : Nat → Bool),
    add (d.scan (fun k => if p k then v k else none))
        (d.scan (fun k => if p k then none else v k)) = d.scan v

def fringe (s : Values) (a b l h : Nat) : Values :=
  fun k => if a ≤ k ∧ k < l ∨ h < k ∧ k ≤ b then s k else none

theorem splitEdges (m : SlidingLaw d) (s : Values) (a b l h : Nat)
    (x : a ≤ h) (y : l ≤ b) :
    m.add (d.scan (observe (observe s a b) l h)) (d.scan (fringe s a b l h)) =
      d.scan (observe s a b) := by
  have e := m.partition (observe s a b) (fun k => decide (l ≤ k ∧ k ≤ h))
  simp only [decide_eq_true_eq] at e
  have eq : (fun k => if l ≤ k ∧ k ≤ h then none else observe s a b k) =
      fringe s a b l h := by
    funext k
    simp only [observe, fringe]
    repeat' split
    all_goals first | rfl | omega
  rw [eq] at e
  exact e

theorem slideExact (m : SlidingLaw d) (s : Values) (a b l h : Nat) (z : S)
    (ok : cacheExact d s (some (a,b,z)))
    (x : a ≤ h) (y : l ≤ b) :
    m.add (m.sub z (d.scan (fringe s a b l h))) (d.scan (fringe s l h a b)) =
      d.scan (observe s l h) := by
  have inter : observe (observe s a b) l h = observe (observe s l h) a b := by
    funext k
    simp only [observe]
    repeat' split
    all_goals first | rfl | omega
  rw [ok a b z rfl, ← splitEdges m s a b l h x y, m.cancel, inter]
  exact splitEdges m s l h a b y x

end PersistCollections.BPlusTree.Cow.Sessions.MVCC

namespace PersistCollections.BPlusTree.Cow.Sessions.MVCC

/-- Dense equal-width half-open windows [0,w) and [d,d+w).
    Count contributions, excluding endpoint probes, page I/O and target lookup. -/
theorem fringeWork (w d : Nat) (overlap : d < w) :
    let common := w - d
    let changed := d + ((d + w) - w)
    changed + 2 * common = 2 * w ∧ (changed < w ↔ w < 2 * common) := by
  dsimp
  omega

end PersistCollections.BPlusTree.Cow.Sessions.MVCC

namespace PersistCollections.BPlusTree.Cow.Sessions.MVCC

/-- With n clients, width w ≥ n, every shared scan sees all targets. -/
theorem sharedCoverage {i n w : Nat} (client : i < n) (width : n ≤ w) :
    i < w := Nat.lt_of_lt_of_le client width

/-- The partitioned workload uses half-open lanes in a dense n*w domain.
    Ordered lanes cannot overlap, and the later lane ends inside the domain. -/
theorem laneSeparation {i j n w : Nat} (before : i < j) (client : j < n)
    (width : n ≤ w) :
    i*w < i*w+w ∧ i*w+w ≤ j*w ∧ j*w+w ≤ n*w := by
  have first := Nat.mul_le_mul_right w (show i + 1 ≤ j from before)
  have last := Nat.mul_le_mul_right w (show j + 1 ≤ n from client)
  rw [Nat.succ_mul] at first last
  exact ⟨by omega, first, last⟩

end PersistCollections.BPlusTree.Cow.Sessions.MVCC

namespace PersistCollections.BPlusTree.Cow.Sessions.MVCC

/-- Streaming count, sum and lookup on a dense interval with one target. -/
def rangeStats (key : Nat) (acc : Nat × Nat × Option Nat) (row : Nat × Nat) :
    Nat × Nat × Option Nat :=
  (acc.1 + 1, acc.2.1 + row.2, if row.1 = key then some row.2 else acc.2.2)

theorem statsTotals (key : Nat) (xs : List (Nat × Nat)) (acc : Nat × Nat × Option Nat) :
    let out := xs.foldl (rangeStats key) acc
    out.1 = acc.1 + xs.length ∧ out.2.1 = acc.2.1 + (xs.map Prod.snd).sum := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨n,s⟩ := ih (rangeStats key acc x)
    simp only [List.foldl_cons, n, s, List.length_cons, List.map_cons, List.sum_cons]
    simp only [rangeStats]
    omega

theorem statsLookup (k v : Nat) (left right : List (Nat × Nat))
    (unique : ∀ x ∈ right, x.1 ≠ k) (acc : Nat × Nat × Option Nat) :
    ((left ++ (k,v) :: right).foldl (rangeStats k) acc).2.2 = some v := by
  have keep (xs : List (Nat × Nat)) (h : ∀ x ∈ xs, x.1 ≠ k) (a : Nat × Nat × Option Nat) :
      (xs.foldl (rangeStats k) a).2.2 = a.2.2 := by
    induction xs generalizing a with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldl_cons, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]
      simp [rangeStats, h x (by simp)]
  rw [List.foldl_append, List.foldl_cons, keep right unique]
  simp [rangeStats]

end PersistCollections.BPlusTree.Cow.Sessions.MVCC

namespace PersistCollections.BPlusTree.Cow.Sessions.MVCC

structure AccessHint where
  lo : Nat
  hi : Nat
  target : Nat

def incompatible (a b : AccessHint) : Prop :=
  a.target = b.target ∨ (a.lo ≤ b.target ∧ b.target ≤ a.hi) ∨
  (b.lo ≤ a.target ∧ a.target ≤ b.hi)

/-- A request may bypass earlier waiters only when their declared accesses
    cannot interfere. This says nothing about undeclared reads or writes. -/
theorem admittedIndependent (s : Values) (earlier : List AccessHint)
    (a b : AccessHint) (queued : a ∈ earlier)
    (ready : ∀ p ∈ earlier, ¬ incompatible p b) (x y : Option String) :
    observe (put s (b.target,y)) a.lo a.hi = observe s a.lo a.hi ∧
    observe (put s (a.target,x)) b.lo b.hi = observe s b.lo b.hi ∧
    put (put s (a.target,x)) (b.target,y) = put (put s (b.target,y)) (a.target,x) := by
  have h := ready a queued
  unfold incompatible at h
  refine ⟨?_, ?_, ?_⟩
  all_goals
    funext k
    simp only [observe, put]
    repeat' split
    all_goals first | rfl | omega

end PersistCollections.BPlusTree.Cow.Sessions.MVCC

namespace PersistCollections.BPlusTree.Cow.Sessions.MVCC

/-- Advisory queue events, including failed validation and retries, cannot
    supply certification. Only successfully published groups change state. -/
inductive AdmissionTrace : Values → List (Option (List Program)) → Values → Prop where
  | nil (s) : AdmissionTrace s [] s
  | idle {s events final} (tail : AdmissionTrace s events final) :
      AdmissionTrace s (none :: events) final
  | publish {s ps edits events final} (checked : Certified s [] ps edits)
      (tail : AdmissionTrace (run s (grouped edits)) events final) :
      AdmissionTrace s (some ps :: events) final

theorem eraseAdmission {s final : Values} {events : List (Option (List Program))}
    (h : AdmissionTrace s events final) :
    CertifiedBatches s (events.filterMap id) final := by
  induction h with
  | nil s => exact .nil s
  | idle _ ih => exact ih
  | publish checked _ ih => exact .step checked ih

theorem admissionSerial {s final : Values} {events : List (Option (List Program))}
    (h : AdmissionTrace s events final) :
    final = sequential s (events.filterMap id).flatten :=
  batchesSerial (eraseAdmission h)

end PersistCollections.BPlusTree.Cow.Sessions.MVCC

namespace PersistCollections.BPlusTree.Cow.Sessions.MVCC

/-- Ready requests remain eligible even when a changed counter removes
    the waiting budget. Additional arrivals depend on the actual scheduler. -/
def admissionBudget (base : Nat) (prev : Option Nat) (now : Nat) : Nat :=
  match prev with
  | none => base
  | some n => if n = now then base else 0

theorem admissionBound (base : Nat) (prev : Option Nat) (now : Nat) :
    admissionBudget base prev now ≤ base := by
  cases prev with
  | none => exact Nat.le_refl _
  | some n => simp [admissionBudget]; split <;> omega

/-- For the same FIFO input of accepted programs, any two gathering
    schedules with certified groups yield the same final state.
    Rejections may change which programs enter this list. -/
theorem feedbackSerial (s a b : Values) (extra : Nat) (left right : List Nat)
    (xs : List Program)
    (h : CertifiedBatches s (Overlay.gather extra left xs) a)
    (k : CertifiedBatches s (Overlay.gather extra right xs) b) : a = b := by
  rw [batchesSerial h, batchesSerial k, Overlay.gatherFIFO, Overlay.gatherFIFO]

end PersistCollections.BPlusTree.Cow.Sessions.MVCC

namespace PersistCollections.BPlusTree.Cow.Sessions.MVCC

/-- Each retry starts with a fresh accumulator. Chunk boundaries of the
    successful scan do not change count, sum or the target row. -/
theorem chunkedStats (key : Nat) (rows : List (Nat × Nat))
    (chunks : List (List (Nat × Nat))) (ordered : chunks.flatten = rows) :
    chunks.foldl (fun a chunk => chunk.foldl (rangeStats key) a) (0,0,none) =
      rows.foldl (rangeStats key) (0,0,none) := by
  subst rows
  generalize (0,0,(none : Option Nat)) = seed
  induction chunks generalizing seed with
  | nil => rfl
  | cons chunk chunks ih =>
    simp only [List.foldl_cons, List.flatten_cons, List.foldl_append]
    exact ih _

end PersistCollections.BPlusTree.Cow.Sessions.MVCC

namespace PersistCollections.BPlusTree.Cow.Sessions.MVCC

def eligible (prior : List AccessHint) (b : AccessHint) : Prop :=
  ∀ a ∈ prior, ¬ incompatible a b

/-- Releasing or unwinding a reservation never blocks an eligible successor. -/
theorem releaseEligible (before after : List AccessHint) (removed next : AccessHint)
    (ready : eligible (before ++ removed :: after) next) :
    eligible (before ++ after) next := by
  intro a ha
  apply ready a
  simp only [List.mem_append, List.mem_cons] at *
  exact ha.imp_right Or.inr

/-- Even a waiting predecessor prevents a conflicting bypass. -/
theorem noOvertake (before after : List AccessHint) (a b : AccessHint)
    (overlap : incompatible b a) : ¬ eligible (before ++ a :: after) b := by
  intro ready
  apply ready a (by simp)
  unfold incompatible at *
  omega

end PersistCollections.BPlusTree.Cow.Sessions.MVCC

namespace PersistCollections.BPlusTree.Cow.Sessions.MVCC

/-- The mixed benchmark moves through all 128 disjoint blocks in a
    permutation. Distinct steps cannot have changed an earlier block. -/
theorem pinnedPermutation (i j : Nat) (hi : i < 128) (hj : j < 128)
    (eq : (79*i+17)%128 = (79*j+17)%128) : i = j := by
  have inv (x : Nat) (hx : x < 128) :
      (47*((79*x+17)%128)+97)%128 = x := by
    rw [← Nat.mod_add_mod, Nat.mul_mod_mod, Nat.mod_add_mod]
    omega
  rw [← inv i hi, eq, inv j hj]

theorem pinnedViews (s : Values) (k width : Nat) (pos : 0 < width)
    (v : String) :
    let last := k + width - 1
    let fresh := put s (k,some v)
    observe s k last k = s k ∧ observe fresh k last k = some v ∧
      ∀ j, k < j → j ≤ last → observe fresh k last j = observe s k last j := by
  dsimp
  have bound : k ≤ k + width - 1 := by omega
  simp [observe, put, bound]
  intro j hj _
  simp [show j ≠ k by omega]

end PersistCollections.BPlusTree.Cow.Sessions.MVCC

namespace PersistCollections.BPlusTree.Cow.Sessions

def frozenRedo (base : Values) (pending : List Change) : Values :=
  fun k => (overlayAt k pending).getD (base k)

theorem frozenViews (base : Values) (pending later : List Change) (lo hi : Nat) :
    MVCC.observe (frozenRedo base pending) lo hi =
      MVCC.observe (run base pending) lo hi ∧
    frozenRedo (run base pending) later = frozenRedo base (pending ++ later) := by
  have eq (s : Values) (xs : List Change) : frozenRedo s xs = run s xs :=
    funext fun k => overlayRun k s xs
  rw [eq, eq, eq]
  simp [run]

theorem frozenRange (b ds : List Change) (hb : Overlay.Sorted b) (hd : Overlay.Sorted ds) :
    let rows := Overlay.emit (Overlay.merge b ds)
    Overlay.Sorted rows ∧ run (fun _ => none) rows =
      frozenRedo (run (fun _ => none) b) ds := by
  obtain ⟨sorted, eq⟩ := Overlay.rangeMerge b ds hb hd
  exact ⟨sorted, eq.trans (funext fun k => (overlayRun k _ ds).symm)⟩

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

/-- An owned snapshot pins the pre-publication base and overlays the
    last sealed put followed by the last active put for each key. -/
theorem pinnedPipelineRecovery (base : Values) (sealed active : List Change)
    (published retired : Bool) (order : retired = true → published = true)
    (lo hi : Nat) :
    let disk := if published then run base (grouped sealed) else base
    let surviving := if retired then [] else sealed
    MVCC.observe (frozenRedo base (grouped (sealed ++ active))) lo hi =
      MVCC.observe (run disk (surviving ++ active)) lo hi := by
  dsimp only
  have exactView : frozenRedo base (grouped (sealed ++ active)) =
      run base (sealed ++ active) := by
    funext k
    rw [frozenRedo, overlayRun, grouped_eq]
  rw [exactView, redoCheckpoint base sealed active published retired order]

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

/-- Sharing an immutable sealed layer with the correct identity and
    replaying the private active layer last is equivalent to a flat copy. -/
theorem sharedLayerExact (s : Values) (sealed active cached : List Change)
    (same : cached = sealed) (lo hi : Nat) :
    MVCC.observe (frozenRedo (frozenRedo s cached) active) lo hi =
      MVCC.observe (frozenRedo s (grouped (sealed ++ active))) lo hi := by
  subst cached
  have eq (v : Values) (xs : List Change) : frozenRedo v xs = run v xs :=
    funext fun k => overlayRun k v xs
  rw [eq, eq, eq, grouped_eq]
  simp [run]

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

/-- Every live view can use its own history and cache on a shared pinned
    prefix. Positional reads have no mutable file cursor in this model. -/
theorem sharedPinReads (pin : Bool) (a : Arenas) (ops : List Action)
    (lim : Limit) (reads : List Access) (other : Limit) (more : List Access) :
    let image := (ops.foldl (advance pin) a pin).take (a pin).length
    cachedFile image lim reads = cachedFile image other more := by
  exact (pinned_cache pin a ops lim reads).trans (pinned_cache pin a ops other more).symm

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

/-- Under exclusive ownership a base is a function of owner and generation.
    Misses reload it. Hits may still have a different pending suffix. -/
theorem baseReuseExact (image : Nat × Nat → Values) (old current : Nat × Nat)
    (pending : List Change) :
    frozenRedo (if old = current then image old else image current) pending =
      run (image current) pending := by
  have h : (if old = current then image old else image current) = image current := by
    split <;> simp_all
  rw [h]
  exact funext fun k => overlayRun k _ _

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

/-- Each entry is a fully acknowledged frame split into successful writes.
    The flag selects synchronous writes or one final data barrier. -/
def barrierTrace (stable : List UInt8) : List (Bool × List (List UInt8)) → List UInt8
  | [] => stable
  | (onWrite, parts) :: rest =>
    barrierTrace (if onWrite then syncedChunks stable parts else stable ++ parts.flatten) rest

theorem barrierTraceExact (stable : List UInt8) (frames : List (Bool × List (List UInt8))) :
    barrierTrace stable frames = stable ++ frames.flatMap (fun f => f.2.flatten) := by
  induction frames generalizing stable with
  | nil => simp [barrierTrace]
  | cons f fs ih =>
    obtain ⟨mode, parts⟩ := f
    simp [barrierTrace, syncedPrefix, ih, List.append_assoc]

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

def fixedDigits : List Nat → List Nat
  | [] => []
  | b :: bs => (b / 16 + 1) :: (b % 16 + 1) :: fixedDigits bs

/-- Projection for valid prefix writes only. The Rust scanner also rejects
    out-of-alphabet digits and nonzero bytes after the first zero. -/
def fixedRead : List Nat → List Nat
  | (a+1) :: (b+1) :: rest => (a*16 + b) :: fixedRead rest
  | _ => []

theorem fixedReadPrefix (complete : List Nat) (tail : List Nat)
    (partialTail : fixedRead tail = []) :
    fixedRead (fixedDigits complete ++ tail) = complete := by
  induction complete with
  | nil => exact partialTail
  | cons b bs ih =>
    have h : b / 16 * 16 + b % 16 = b := by omega
    simp [fixedDigits, fixedRead, h, ih]

theorem fixedOddTail (complete : List Nat) (next padding : Nat) :
    fixedRead (fixedDigits complete ++ (next / 16 + 1) :: List.replicate padding 0) =
      complete := by
  apply fixedReadPrefix
  cases padding <;> simp [List.replicate_succ, fixedRead]

theorem fixedZeroTail (complete : List Nat) (padding : Nat) :
    fixedRead (fixedDigits complete ++ List.replicate padding 0) = complete := by
  apply fixedReadPrefix
  cases padding <;> simp [List.replicate_succ, fixedRead]

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

/-- Before activation the newest segment has no logical records. Recovery
    may publish and retire its predecessor without losing acknowledged puts. -/
theorem earlySuccessor (s : Values) (active : List Change)
    (published retired : Bool) (order : retired = true → published = true) :
    let base := if published then run s (grouped active) else s
    let surviving := if retired then [] else active
    run base (surviving ++ []) = run s active := by
  simpa using redoCheckpoint s active [] published retired order

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

/-- Before directory sync either directory image may survive. After switching
    to the empty successor, later acknowledgements belong to that log. -/
inductive SpareCut where
  | beforePublish
  | published
  | unlinked (oldSurvives : Bool)
  | directorySynced
  | switched

def spareRecover (s : Values) (old later : List Change) (cut : SpareCut) : Values :=
  let base := run s (grouped old)
  match cut with
  | .beforePublish => run s old
  | .published | .unlinked true => run base old
  | .unlinked false | .directorySynced => base
  | .switched => run base later

theorem spareRecoveryExact (s : Values) (old later : List Change) (cut : SpareCut) :
    spareRecover s old later cut =
      run s (old ++ match cut with | .switched => later | _ => []) := by
  have h : run s (old ++ later) = run (run s old) later := List.foldl_append
  cases cut with
  | unlinked b => cases b <;> simp [spareRecover, grouped_eq, redoIdempotent]
  | _ => simp [spareRecover, grouped_eq, redoIdempotent, h]

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

/-- Any policy and access history on the pinned prefix give the same
    lookup after applying the sealed segment and then the active puts. -/
theorem cachedFrozenExact (pin : Bool) (a : Arenas) (ops : List Action)
    (lim : Limit) (reads : List Access) (decode : PageFile → Values)
    (sealed active : List Change) :
    let image := (ops.foldl (advance pin) a pin).take (a pin).length
    frozenRedo (frozenRedo (decode (cachedFile image lim reads)) sealed) active =
      run (decode (a pin)) (sealed ++ active) := by
  have eq (s : Values) (xs : List Change) : frozenRedo s xs = run s xs :=
    funext fun k => overlayRun k s xs
  dsimp only
  rw [pinned_cache pin a ops lim reads, eq, eq]
  simp [run]

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

/-- Carrying the pinned generation's earlier access history through a
    rotation and starting with a fresh pool yield the same logical view. -/
theorem handoffExact (pin : Bool) (a : Arenas) (ops : List Action)
    (lim : Limit) (before after : List Access) (decode : PageFile → Values)
    (sealed active : List Change) :
    let image := (ops.foldl (advance pin) a pin).take (a pin).length
    let view := fun reads =>
      frozenRedo (frozenRedo (decode (cachedFile image lim reads)) sealed) active
    view (before ++ after) = view after :=
  (cachedFrozenExact pin a ops lim (before ++ after) decode sealed active).trans
    (cachedFrozenExact pin a ops lim after decode sealed active).symm

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions.PinnedResults

variable {K V : Type} [DecidableEq K]

/-- None means uncached; some none is a verified absence in this snapshot. -/
abbrev Entries (K V : Type) := K → Option (Option V)

structure Request (K : Type) where
  key : K
  bypass : Bool
  keep : K → Bool

def exactFor (source : K → Option V) (c : Entries K V) : Prop :=
  ∀ k v, c k = some v → v = source k

def probe (load : K → Option V) (c : Entries K V) (r : Request K) :=
  if r.bypass then load r.key else (c r.key).getD (load r.key)

def update (load : K → Option V) (c : Entries K V) (r : Request K) : Entries K V :=
  fun k => if r.keep k then
    if k = r.key ∧ r.bypass = false then some (probe load c r) else c k
  else none

omit [DecidableEq K] in
theorem probeExact (source load : K → Option V) (same : ∀ k, load k = source k)
    (c : Entries K V) (ok : exactFor source c) (r : Request K) :
    probe load c r = source r.key := by
  cases h : c r.key with
  | none => simp [probe, h, same]
  | some v => simp [probe, h, same, ok _ _ h]

theorem updateExact (source load : K → Option V) (same : ∀ k, load k = source k)
    (c : Entries K V) (ok : exactFor source c) (r : Request K) :
    exactFor source (update load c r) := by
  intro k v h
  unfold update at h
  split at h
  · split at h
    · rename_i hit
      rw [← Option.some.inj h, probeExact source load same c ok r, hit.1]
    · exact ok _ _ h
  · contradiction

def reads (load : K → Option V) (c : Entries K V) : List (Request K) → List (Option V)
  | [] => []
  | r :: rs => probe load c r :: reads load (update load c r) rs

/-- Arbitrary admission, eviction and bypass choices preserve lookup order
    and negative answers if the miss decoder implements the pinned source. -/
theorem readsExact (source load : K → Option V) (same : ∀ k, load k = source k)
    (c : Entries K V) (ok : exactFor source c) (rs : List (Request K)) :
    reads load c rs = rs.map (fun r => source r.key) := by
  induction rs generalizing c with
  | nil => rfl
  | cons r rs ih =>
    rw [reads, List.map_cons, probeExact source load same c ok r,
        ih _ (updateExact source load same c ok r)]

end PersistCollections.BPlusTree.Cow.Sessions.PinnedResults

namespace PersistCollections.BPlusTree.Cow.Sessions.PinnedResults

/-- Count unordered pairs of positions whose observations agree. -/
def equalPairs {A : Type} [DecidableEq A] : List A → Nat
  | [] => 0
  | x :: xs => xs.count x + equalPairs xs

/-- The number added by recording a new key or page is exactly its
    previous frequency. -/
theorem equalPairsAppend {A : Type} [DecidableEq A] (xs : List A) (x : A) :
    equalPairs (xs ++ [x]) = equalPairs xs + xs.count x := by
  induction xs with
  | nil => simp [equalPairs]
  | cons y ys ih =>
    by_cases h : x = y
    · subst y
      simp [equalPairs, List.count_append, ih]
      omega
    · have ne := Ne.symm h
      simp [equalPairs, List.count_append, ih, h, ne]
      omega

/-- Saturating the two products before capping them at the number of
    observed pairs does not affect the strict comparison. -/
theorem localityScore (keys pages entries slots pairs limit : Nat)
    (bounded : pairs ≤ limit) :
    (min (min (keys * entries) limit) pairs >
      min (min (pages * slots) limit) pairs) ↔
    (min (keys * entries) pairs > min (pages * slots) pairs) := by
  omega

/-- Any sequence of locality decisions is transparent for a pinned source. -/
theorem localityReads {K V : Type} [DecidableEq K] (source load : K → Option V)
    (same : ∀ k, load k = source k) (rs : List (Request K × Bool)) :
    reads load (fun _ => none) (rs.map fun r => {r.1 with bypass := r.2}) =
      rs.map (fun r => source r.1.key) := by
  rw [readsExact source load same _ (by intro k v h; contradiction)]
  simp [Function.comp_def]

end PersistCollections.BPlusTree.Cow.Sessions.PinnedResults

namespace PersistCollections.BPlusTree.Cow.Sessions.PinnedResults

/-- Payload accounting only. Metadata and allocator retention are extra. -/
theorem payloadBound (total reserve size : Nat) :
    ((total - reserve) / size) * size + min reserve total ≤ total := by
  have h := Nat.div_mul_le_self (total - reserve) size
  omega

variable {K V H : Type} [DecidableEq K]

/-- A hint can change the next load path. A handoff may discard all local
    entries after the current lookup, in addition to ordinary evictions. -/
def pageReads (load : H → K → Option V) (c : Entries K V) :
    List (Request K × H × Bool) → List (Option V)
  | [] => []
  | (r, hint, release) :: rs =>
    probe (load hint) c r :: pageReads load
      (if release then fun _ => none else update (load hint) c r) rs

theorem pageReadsExact (source : K → Option V) (load : H → K → Option V)
    (same : ∀ h k, load h k = source k) (c : Entries K V)
    (ok : exactFor source c) (rs : List (Request K × H × Bool)) :
    pageReads load c rs = rs.map (fun r => source r.1.key) := by
  induction rs generalizing c with
  | nil => rfl
  | cons a rs ih =>
    rcases a with ⟨r, hint, release⟩
    rw [pageReads, List.map_cons, probeExact source _ (same hint) c ok r]
    congr 1
    apply ih
    split
    · intro k v h; contradiction
    · exact updateExact source _ (same hint) c ok r

end PersistCollections.BPlusTree.Cow.Sessions.PinnedResults

namespace PersistCollections.BPlusTree.Cow.Sessions

/-- Byte offsets touched by successful positioned reads, ignoring speculative
    kernel readahead. The final read may be shorter than the scratch buffer. -/
def warmOffsets (capacity : Nat) (positive : 0 < capacity) (start remaining : Nat) : List Nat :=
  if _h : remaining = 0 then [] else
    let n := min remaining capacity
    List.range' start n ++ warmOffsets capacity positive (start+n) (remaining-n)
termination_by remaining
decreasing_by simp_wf; omega

theorem warmCoverage (capacity : Nat) (positive : 0 < capacity) (start remaining : Nat) :
    warmOffsets capacity positive start remaining = List.range' start remaining := by
  induction remaining using Nat.strongRecOn generalizing start with
  | ind remaining ih =>
    rw [warmOffsets]
    split
    · subst remaining; simp
    · simp only
      rw [ih (remaining - min remaining capacity) (by omega)]
      rw [List.range'_append_1]
      congr 1
      omega

theorem warmBound (capacity : Nat) (positive : 0 < capacity) (requested published i : Nat)
    (hit : i ∈ warmOffsets capacity positive 0 (min requested published)) :
    i < requested ∧ i < published := by
  rw [warmCoverage, List.mem_range'] at hit
  obtain ⟨j, hj, eq⟩ := hit
  simp at eq
  omega

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

/-- Strict cost improvement under the caller's forecast, not a wall-clock guarantee. -/
theorem warmCheaper (size budget touches cold hot setup : Nat) :
    (size ≠ 0 ∧ size ≤ budget ∧ touches * (cold - hot) > setup) ↔
    (0 < size ∧ size ≤ budget ∧ setup + touches * hot < touches * cold) := by
  rw [Nat.mul_sub]
  omega

theorem warmProductFits (touches cold hot : Nat)
    (a : touches < 2^64) (b : cold < 2^64) :
    touches * (cold - hot) < 2^128 := by
  have h := Nat.mul_le_mul (show touches ≤ 2^64-1 by omega)
    (show cold-hot ≤ 2^64-1 by omega)
  omega

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

/-- Before and after a positioned zero write, the newly extended fixed
    segment contains exactly the same bytes. The cursor remains at zero. -/
theorem primeFixedEmpty (n : Nat) (completed : Bool) :
    (if completed then 0 :: List.replicate n (0 : Nat)
     else List.replicate (n+1) 0) = List.replicate (n+1) 0 := by
  cases completed <;> simp [List.replicate_succ]

theorem primeFixedRecovery (n : Nat) (completed : Bool) :
    fixedRead (if completed then 0 :: List.replicate n 0
               else List.replicate (n+1) 0) = [] := by
  rw [primeFixedEmpty]
  simpa [fixedDigits] using fixedZeroTail [] (n+1)

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

/-- Overlapping pins exclude recycling. The new committed page file is
    an extension; an address alone would not justify reuse after recycling. -/
theorem inheritedPool {file : PageFile} {lim : Limit} {p : Pool}
    (valid : Good file lim p) (suffix : PageFile) : Good (file ++ suffix) lim p := by
  refine ⟨valid.1, valid.2.1, ?_⟩
  intro f member
  have h := valid.2.2 f member
  have lt : f.addr < file.length := by
    apply Nat.lt_of_not_ge
    intro outside
    rw [List.getElem?_eq_none outside] at h
    simp at h
  rw [List.getElem?_append_left lt]
  exact h

theorem inheritedRead {file : PageFile} {lim : Limit} {p : Pool}
    (valid : Good file lim p) (suffix : PageFile) (a : Address) :
    readAt (file ++ suffix) p a = (file ++ suffix)[a]?.join :=
  hit_or_miss (inheritedPool valid suffix) a

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

/-- Removing a resident old root from any FIFO position releases its exact
    charge. Its children remain usable under the overlapping pin. -/
theorem retireRoot {file : PageFile} {lim : Limit} (front back : Pool) (root : Frame)
    (valid : Good file lim (front ++ root :: back)) :
    Good file lim (front ++ back) ∧
    used (front ++ back) + root.charge = used (front ++ root :: back) := by
  have size : used (front ++ back) + root.charge = used (front ++ root :: back) := by
    simp [used]
    omega
  obtain ⟨count, bytes, sound⟩ := valid
  refine ⟨⟨?_, by omega, ?_⟩, size⟩
  · simp at count ⊢
    omega
  · intro f member
    apply sound
    simp at member ⊢
    exact member.imp id Or.inr

theorem transferredRootRead {file : PageFile} {lim : Limit} (front back : Pool)
    (root : Frame) (valid : Good file lim (front ++ root :: back))
    (suffix : PageFile) (newRoot : Access) (addr : Address) :
    readAt (file ++ suffix) (fetch (file ++ suffix) lim (front ++ back) newRoot) addr =
      (file ++ suffix)[addr]?.join :=
  hit_or_miss (fetch_good (inheritedPool (retireRoot front back root valid).1 suffix) newRoot) addr

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

/-- A mapped view ends at the pinned prefix, even if the publisher has
    already appended a suffix. No upper-bound premise on requests is needed. -/
theorem frozenMappingExact {α : Type} (file suffix : PageFile) (lim : Limit)
    (path : List (Address × Pool)) (valid : ∀ x ∈ path, Good file lim x.2)
    (resume : List (Option DiskPage) → α) :
    resume (path.map (fun x => readAt ((file ++ suffix).take file.length) x.2 x.1)) =
      resume (path.map (fun x => file[x.1]?.join)) := by
  rw [List.take_left]
  exact scanDescentExact file lim path valid resume

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

/-- A bounded prefault can leave any subset resident. On nonresident
    addresses normal demand reads still access the pinned file. -/
theorem prefaultReads (file suffix : PageFile) (budget : Nat)
    (resident : Nat → Bool) (a : Nat) :
    (if a < min budget file.length ∧ resident a then (file ++ suffix)[a]?
     else file[a]?) = file[a]? := by
  split
  · exact List.getElem?_append_left (by omega)
  · rfl

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

theorem warmRangeExact (capacity : Nat) (positive : 0 < capacity)
    (start bytes published i : Nat) :
    i ∈ warmOffsets capacity positive start (min bytes (published - start)) ↔
      start ≤ i ∧ i < start + bytes ∧ i < published := by
  rw [warmCoverage, List.mem_range']
  simp only [Nat.one_mul]
  constructor
  · rintro ⟨j, hj, rfl⟩; omega
  · intro h; exact ⟨i - start, by omega, by omega⟩

theorem warmRangeReads (file suffix : PageFile) (capacity : Nat) (positive : 0 < capacity)
    (start bytes i : Nat)
    (hit : i ∈ warmOffsets capacity positive start (min bytes (file.length - start))) :
    (file ++ suffix)[i]? = file[i]? :=
  List.getElem?_append_left ((warmRangeExact _ positive _ _ _ _).mp hit).2.2

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

def chooseBoundary (budget dense padded : Nat) : Bool :=
  decide (padded ≤ budget ∨ padded < dense)

theorem placementFits (budget dense padded : Nat) :
    let selected := if chooseBoundary budget dense padded then padded else dense
    (selected ≤ budget ↔ dense ≤ budget ∨ padded ≤ budget) ∧
    (budget < selected → selected = min dense padded) := by
  by_cases h : padded ≤ budget ∨ padded < dense <;> simp [chooseBoundary, h] <;> omega

theorem placementGap (budget dense padded tail size unit : Nat)
    (u : 0 < unit) (s : 0 < size) :
    let gap := if chooseBoundary budget dense padded then leafGap tail size unit else 0
    gap < size ∧ (gap ≠ 0 → (tail + gap) % unit + size ≤ unit) := by
  have ⟨bound, fits, large⟩ := leafContained tail size unit u s
  dsimp
  split
  · exact ⟨bound, fun h => fits (Nat.le_of_not_gt (fun gt => h (large gt)))⟩
  · simp [s]

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

def sampleScale (bytes total count reserve : Nat) :=
  (bytes * total + (count - 1)) / count + reserve

theorem samplePlacementOrder (dense padded total count reserve : Nat)
    (h : dense ≤ padded) :
    sampleScale dense total count reserve ≤ sampleScale padded total count reserve :=
  Nat.add_le_add_right (divMonotone (Nat.add_le_add_right (Nat.mul_le_mul_right total h) _)) _

theorem sampleScaleBudget (bytes total count reserve budget : Nat)
    (h : 0 < count) (r : reserve ≤ budget) :
    sampleScale bytes total count reserve ≤ budget ↔
    bytes * total ≤ (budget - reserve) * count := by
  unfold sampleScale
  rw [← Nat.le_sub_iff_add_le r, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul h, Nat.succ_mul]
  omega

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

def stratumBase (total groups i : Nat) :=
  i * (total / groups) + min i (total % groups)

def blockStart (total groups block i draw : Nat) :=
  stratumBase total groups i +
    draw % (total / groups + (if i < total % groups then 1 else 0) - block + 1)

theorem stratumOrder (total groups block i draw : Nat) (h : block ≤ total / groups) :
    stratumBase total groups i ≤ blockStart total groups block i draw ∧
    blockStart total groups block i draw + block ≤ stratumBase total groups (i+1) := by
  unfold blockStart stratumBase
  rw [Nat.succ_mul]
  have m := Nat.mod_lt draw (show 0 < total / groups + (if i < total % groups then 1 else 0) - block + 1 by omega)
  split at m <;> split <;> omega

theorem stratumBound (total groups block i draw : Nat) (h : block ≤ total / groups)
    (hi : i < groups) :
    blockStart total groups block i draw + block ≤ total := by
  apply Nat.le_trans (stratumOrder total groups block i draw h).2
  unfold stratumBase
  have m := Nat.mul_le_mul_right (total / groups) (show i + 1 ≤ groups from hi)
  have d := Nat.mod_add_div total groups
  omega

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

def payloadScale (bytes total count reserve population sampled : Nat) :=
  sampleScale (bytes - sampled) total count (population + reserve)

theorem payloadOrder (dense padded total count reserve population sampled : Nat)
    (h : dense ≤ padded) :
    payloadScale dense total count reserve population sampled ≤
    payloadScale padded total count reserve population sampled :=
  samplePlacementOrder _ _ _ _ _ (Nat.sub_le_sub_right h sampled)

theorem payloadBudget (bytes total count reserve population sampled budget : Nat)
    (h : 0 < count) (r : population + reserve ≤ budget) :
    payloadScale bytes total count reserve population sampled ≤ budget ↔
    (bytes - sampled) * total ≤ (budget - (population + reserve)) * count :=
  sampleScaleBudget _ _ _ _ _ h r

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

theorem rotatedCoverage (capacity : Nat) (positive : 0 < capacity)
    (pivot published : Nat) :
    let cut := min pivot published
    List.Perm (warmOffsets capacity positive cut (published - cut) ++
      warmOffsets capacity positive 0 cut) (List.range' 0 published) := by
  intro cut
  rw [warmCoverage, warmCoverage]
  apply List.Perm.trans List.perm_append_comm
  have h : cut + (published - cut) = published := by unfold cut; omega
  have eq : List.range' 0 cut ++ List.range' cut (published - cut) = List.range' 0 published := by
    conv => lhs; rhs; arg 1; rw [← Nat.zero_add cut]
    rw [List.range'_append_1, h]
  rw [eq]

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

def observedCut (same : Bool) (samples minimum hits candidate : Nat) :=
  if same ∧ minimum ≤ samples ∧ samples / 2 < hits then candidate else 0

theorem staleForward (same : Bool) (samples minimum hits candidate : Nat)
    (reject : same = false ∨ samples < minimum ∨ hits + hits ≤ samples) :
    observedCut same samples minimum hits candidate = 0 := by
  unfold observedCut
  split
  · rcases reject with h | h | h <;> first | omega | simp_all
  · rfl

theorem observedCoverage (capacity : Nat) (positive : 0 < capacity)
    (same : Bool) (samples minimum hits candidate published : Nat) :
    let cut := min (observedCut same samples minimum hits candidate) published
    List.Perm (warmOffsets capacity positive cut (published - cut) ++
      warmOffsets capacity positive 0 cut) (List.range' 0 published) :=
  rotatedCoverage capacity positive _ published

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

def correctionBytes (distance risk budget first last : Nat) :=
  if distance < risk then min budget (last - first) else 0

theorem correctionBound (distance risk budget first last : Nat) (h : first ≤ last) :
    let n := correctionBytes distance risk budget first last
    n ≤ budget ∧ first + n ≤ last ∧ (risk ≤ distance → n = 0) := by
  unfold correctionBytes
  split <;> simp <;> omega

theorem correctionReads (file suffix : PageFile) (capacity : Nat) (positive : 0 < capacity)
    (distance risk budget first last i : Nat) (h : first ≤ last) (e : last ≤ file.length)
    (hit : i ∈ warmOffsets capacity positive first
      (correctionBytes distance risk budget first last)) :
    (file ++ suffix)[i]? = file[i]? := by
  have b := (correctionBound distance risk budget first last h).2.1
  apply warmRangeReads file suffix capacity positive first
    (correctionBytes distance risk budget first last)
  rw [Nat.min_eq_left (by omega)]
  exact hit

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

/-- A positioned zero write interrupted after any prefix of an empty
    segment leaves exactly the same logical bytes, including short writes. -/
theorem primeRangeEmpty (capacity written : Nat) (h : written ≤ capacity) :
    List.replicate written (0 : Nat) ++
      (List.replicate capacity 0).drop written = List.replicate capacity 0 := by
  rw [List.drop_replicate]
  induction written generalizing capacity with
  | zero => simp
  | succ n ih =>
    cases capacity with
    | zero => omega
    | succ m =>
      rw [List.replicate_succ, List.cons_append, Nat.succ_sub_succ, ih m (by omega), List.replicate_succ]

theorem primeRangeRecovery (capacity written : Nat) (h : written ≤ capacity) :
    fixedRead (List.replicate written 0 ++
      (List.replicate capacity 0).drop written) = [] := by
  rw [primeRangeEmpty capacity written h]
  simpa [fixedDigits] using fixedZeroTail [] capacity

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

/-- A partial prime can stop at an odd byte. The next complete log may
    extend beyond the prediction or use less than the predicted range. -/
theorem primePrefixReplay (limit estimate written : Nat)
    (fits : estimate ≤ limit) (cut : written ≤ 2 * estimate)
    (log : List Nat) (room : (fixedDigits log).length ≤ 2 * limit) :
    let empty := List.replicate written (0 : Nat) ++
      (List.replicate (2 * limit) 0).drop written
    fixedRead (fixedDigits log ++ empty.drop (fixedDigits log).length) = log ∧
    (fixedDigits log ++ empty.drop (fixedDigits log).length).length = 2 * limit := by
  dsimp only
  rw [primeRangeEmpty (2 * limit) written (by omega), List.drop_replicate]
  exact ⟨fixedZeroTail log _, by simp only [List.length_append, List.length_replicate]; omega⟩

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

def forecastStep (cap weight sample : Nat) (old : Option Nat) : Nat :=
  match old with
  | none => min sample cap
  | some n => (n * weight + min sample cap) / (weight + 1)

theorem forecastBound (cap weight sample : Nat) (old : Option Nat)
    (valid : ∀ n, old = some n → n ≤ cap) :
    forecastStep cap weight sample old ≤ cap := by
  cases old with
  | none => exact Nat.min_le_right _ _
  | some n =>
    have h := Nat.mul_le_mul_right weight (valid n rfl)
    have hs := Nat.min_le_right sample cap
    simp only [forecastStep]
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul, Nat.mul_succ]
    omega

/-- Samples come only from successful checkpoints. No relation between
    the forecast and the future segment's actual byte count is required. -/
def forecastHistory (cap weight : Nat) : List Nat → Option Nat
  | [] => none
  | x :: xs => some (forecastStep cap weight x (forecastHistory cap weight xs))

theorem forecastHistoryBound (cap weight : Nat) (samples : List Nat) :
    ∀ n, forecastHistory cap weight samples = some n → n ≤ cap := by
  induction samples with
  | nil => simp [forecastHistory]
  | cons x xs ih =>
    intro n h
    cases Option.some.inj h
    exact forecastBound cap weight x _ ih

theorem forecastReplay (cap weight limit cold written : Nat) (samples : List Nat)
    (log : List Nat) (room : (fixedDigits log).length ≤ 2 * limit)
    (cut : written ≤ 2 * min ((forecastHistory cap weight samples).getD (min cold cap)) limit) :
    fixedRead (fixedDigits log ++ (List.replicate written 0 ++
      (List.replicate (2 * limit) 0).drop written).drop (fixedDigits log).length) = log :=
  (primePrefixReplay limit _ written (Nat.min_le_right _ _) cut log room).1

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

/-- Newest sample first. The physical ring may enumerate the window in
    any permutation since the estimate uses only its maximum. -/
def peakHint (cap cold extra : Nat) (window : List Nat) : Nat :=
  min (if window.isEmpty then cold else window.foldr max 0 + extra) cap

theorem peakBound (cap cold extra : Nat) (window : List Nat) :
    peakHint cap cold extra window ≤ cap := Nat.min_le_right _ _

theorem peakCovers (cap cold extra x : Nat) {window : List Nat} (h : x ∈ window) :
    min (x + extra) cap ≤ peakHint cap cold extra window := by
  have aux : ∀ l : List Nat, x ∈ l → x ≤ l.foldr max 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a rest ih =>
      intro hx
      rw [List.foldr_cons]
      rcases List.mem_cons.mp hx with eq | mem
      · subst a; exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih mem) (Nat.le_max_right _ _)
  have le := aux window h
  cases window with
  | nil => contradiction
  | cons a rest =>
    simp only [peakHint, List.isEmpty_cons, Bool.false_eq_true, ite_false]
    omega

theorem peakPerm (cap cold extra : Nat) {xs ys : List Nat} (p : xs.Perm ys) :
    peakHint cap cold extra xs = peakHint cap cold extra ys := by
  have e : xs.foldr max 0 = ys.foldr max 0 := by
    induction p with
    | nil => rfl
    | cons x _ ih => simp [ih]
    | swap => simp only [List.foldr_cons]; omega
    | trans _ _ a b => exact a.trans b
  have len := p.length_eq
  unfold peakHint
  rw [e]
  cases xs <;> cases ys <;> simp_all

theorem predictorReplay (hint limit written : Nat)
    (log : List Nat) (room : (fixedDigits log).length ≤ 2 * limit)
    (cut : written ≤ 2 * min hint limit) :
    fixedRead (fixedDigits log ++ (List.replicate written 0 ++
      (List.replicate (2 * limit) 0).drop written).drop (fixedDigits log).length) = log :=
  (primePrefixReplay limit _ written (Nat.min_le_right _ _) cut log room).1

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

/-- At any cut of successor preparation, replaying the old segment
    followed by the empty successor yields exactly the old log. After
    publication of that log into the base, a complete successor replays
    only its own bytes. Publication ordering is a separate obligation. -/
theorem preparedPrefixHandoff (limit hint written pad : Nat)
    (old next : List Nat) (fits : hint ≤ limit) (cut : written ≤ 2 * hint)
    (room : (fixedDigits next).length ≤ 2 * limit) :
    let spare := List.replicate written 0 ++
      (List.replicate (2 * limit) 0).drop written
    fixedRead (fixedDigits old ++ List.replicate pad 0) ++ fixedRead spare = old ∧
    fixedRead (fixedDigits next ++ spare.drop (fixedDigits next).length) = next := by
  dsimp only
  constructor
  · rw [fixedZeroTail, primeRangeRecovery _ _ (by omega), List.append_nil]
  · exact (primePrefixReplay limit hint written fits cut next room).1

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions.RedoFrames

abbrev Bytes := List UInt8

/-- The reference seals independent frames, then concatenates. -/
def separate (pack : Nat → Bytes → Bytes) (offset : Nat) : List Bytes → Bytes
  | [] => []
  | p :: ps =>
    let frame := pack offset p
    frame ++ separate pack (offset + frame.length) ps

/-- The contiguous layout records reserved lengths before choosing the
    group base offset. Each step consumes exactly one payload slice. -/
def contiguous (pack : Nat → Bytes → Bytes) (header trailer base used : Nat) :
    List Nat → Bytes → Bytes
  | [], _ => []
  | n :: ns, raw =>
    let len := header + n + trailer
    pack (base + used) ((raw.drop header).take n) ++
      contiguous pack header trailer base (used + len) ns (raw.drop len)

def reserve (header trailer : Nat) (p : Bytes) : Bytes :=
  List.replicate header 0 ++ p ++ List.replicate trailer 0

theorem sameBytes (pack : Nat → Bytes → Bytes) (header trailer base used : Nat)
    (size : ∀ off p, (pack off p).length = header + p.length + trailer)
    (parts : List Bytes) :
    contiguous pack header trailer base used (parts.map List.length)
      (parts.flatMap (reserve header trailer)) = separate pack (base + used) parts := by
  induction parts generalizing used with
  | nil => rfl
  | cons p ps ih =>
    let rest := ps.flatMap (reserve header trailer)
    have h : (reserve header trailer p).length = header + p.length + trailer := by
      simp [reserve, Nat.add_assoc]
    have drop : (reserve header trailer p ++ rest).drop (header + p.length + trailer) = rest := by
      rw [← h, List.drop_left]
    have take : ((reserve header trailer p ++ rest).drop header).take p.length = p := by
      unfold reserve
      rw [List.append_assoc, List.append_assoc]
      have aux : ∀ xs : Bytes, (List.replicate header 0 ++ xs).drop header = xs := by
        intro xs
        simp
      rw [aux, List.take_left]
    simp only [List.map_cons, List.flatMap_cons, contiguous, separate]
    rw [take, drop, ih, size, Nat.add_assoc base used]

end PersistCollections.BPlusTree.Cow.Sessions.RedoFrames

namespace PersistCollections.BPlusTree.Cow.Sessions

/-- The outer frame decoder checks for the entire declared length before
    exposing any row. Invalid complete frames cause open to fail and are excluded
    from the successful recovery relation. -/
def atomicRows (decode : List UInt8 → Option (List Change)) (len : Nat)
    (bytes : List UInt8) : Option (List Change) :=
  if bytes.length < len then some [] else decode (bytes.take len)

theorem atomicFrameCut (decode : List UInt8 → Option (List Change))
    (frame : List UInt8) (batch : List Change) (cut : Nat)
    (valid : decode frame = some batch) :
    atomicRows decode frame.length (frame.take cut) =
      some (if cut < frame.length then [] else batch) := by
  unfold atomicRows
  by_cases h : cut < frame.length
  · simp [h, List.length_take, show min cut frame.length < frame.length by omega]
  · simp [h, List.take_of_length_le (Nat.le_of_not_gt h), valid]

theorem atomicPipelineRecovery (s : Values) (sealed active batch later : List Change)
    (decode : List UInt8 → Option (List Change)) (frame : List UInt8)
    (valid : decode frame = some batch) (cut : Nat)
    (published removed spare : Bool)
    (commit : removed = true → published = true)
    (barrier : spare = true → removed = true) :
    (atomicRows decode frame.length (frame.take cut)).map (fun rows =>
      let live := active ++ rows
      let base := if published then run s (grouped sealed) else s
      let recovered := if spare then run base (grouped live)
                       else run base ((if removed then [] else sealed) ++ live)
      run recovered later) =
    some (run (run (run s (sealed ++ active))
      (if cut < frame.length then [] else batch)) later) := by
  rw [atomicFrameCut decode frame batch cut valid]
  let rows := if cut < frame.length then [] else batch
  have h := pipelineGroupPrefix s sealed active rows later rows.length
    published removed spare commit barrier
  simp only [List.take_length] at h
  exact congrArg some h

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

/-- Each explicit rotation joins the previous publication before
    sealing another segment. A crash can interrupt only the final pair. -/
def joinedPublications (base : Values) : List (List Change) → Values
  | [] => base
  | log :: more => joinedPublications (run base (grouped log)) more

theorem joinedPublicationsExact (base : Values) (logs : List (List Change)) :
    joinedPublications base logs = run base logs.flatten := by
  induction logs generalizing base with
  | nil => rfl
  | cons log logs ih =>
    rw [joinedPublications, ih, grouped_eq, List.flatten_cons]
    exact List.foldl_append.symm

theorem explicitCheckpointRecovery (s : Values) (logs : List (List Change))
    (sealed live later : List Change) (first : Nat) (published removed spare : Bool)
    (commit : removed = true → published = true)
    (barrier : spare = true → removed = true) :
    let base := joinedPublications s logs
    let root := if published then run base (grouped sealed) else base
    let recovered := if spare then run root (grouped live)
                     else run root ((if removed then [] else sealed) ++ live)
    (epochNames first removed spare).length ≤ 2 ∧
    run recovered later = run s (logs.flatten ++ (sealed ++ live ++ later)) := by
  refine ⟨?_, ?_⟩
  · rcases preparedEpochs first removed spare barrier with h | h | h <;> simp [h]
  · have h := preparedRecovery (joinedPublications s logs) sealed live later
      published removed spare commit barrier
    rw [h, joinedPublicationsExact]
    exact List.foldl_append.symm

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

/-- Each decision follows a synced interval. A hard rotation can always
    be represented by a true decision, independent of soft hints. -/
def hintedState (s : Values) (pending : List Change) :
    List (List Change × Bool) → Values × List Change
  | [] => (s, pending)
  | (rows, due) :: tail =>
    let all := pending ++ rows
    if due then hintedState (run s (grouped all)) [] tail
    else hintedState s all tail

theorem hintedCheckpointExact (s : Values) (pending : List Change)
    (steps : List (List Change × Bool)) :
    let result := hintedState s pending steps
    run result.1 result.2 = run s (pending ++ steps.flatMap Prod.fst) := by
  induction steps generalizing s pending with
  | nil => simp [hintedState]
  | cons step tail ih =>
    rcases step with ⟨rows,due⟩
    cases due <;> simp only [hintedState, List.flatMap_cons, Bool.false_eq_true,
      ↓reduceIte, ih, grouped_eq, List.nil_append, List.append_assoc] <;>
      simp [run, List.foldl_append]

theorem hintedRecovery (s : Values) (steps : List (List Change × Bool))
    (later : List Change) (published retired : Bool)
    (order : retired = true → published = true) :
    let result := hintedState s [] steps
    let base := if published then run result.1 (grouped result.2) else result.1
    let log := if retired then [] else result.2
    run base (log ++ later) = run s (steps.flatMap Prod.fst ++ later) := by
  have h := redoCheckpoint (hintedState s [] steps).1 (hintedState s [] steps).2 later
    published retired order
  have exactState := hintedCheckpointExact s [] steps
  simp only [List.nil_append] at exactState
  refine h.trans ?_
  have append (a : Values) (xs : List Change) :
      run a (xs ++ later) = run (run a xs) later := List.foldl_append
  rw [append, exactState, append]

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

theorem paddingOrExact (xs : List UInt8) (acc : UInt8) :
    xs.foldl (· ||| ·) acc = 0 ↔ acc = 0 ∧ ∀ x ∈ xs, x = 0 := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    have pair : acc ||| x = 0 ↔ acc = 0 ∧ x = 0 := by bv_decide
    simp [ih, pair, and_assoc]

theorem paddingBlocksExact (blocks : List (List UInt8)) :
    (∀ b ∈ blocks, b.foldl (· ||| ·) 0 = 0) ↔ ∀ x ∈ blocks.flatten, x = 0 := by
  simp only [paddingOrExact, true_and, List.mem_flatten]
  constructor
  · rintro h x ⟨b,mem,hx⟩
    exact h b mem x hx
  · intro h b mem x hx
    exact h x ⟨b,mem,hx⟩

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

/-- Capacity rotations can partition the stream differently from soft hints. -/
theorem checkpointScheduleIndependent (s : Values) (a b : List (List Change × Bool))
    (same : a.flatMap Prod.fst = b.flatMap Prod.fst) (later : List Change)
    (pa ra pb rb : Bool) (ha : ra = true → pa = true) (hb : rb = true → pb = true) :
    let recover := fun (steps : List (List Change × Bool)) (p r : Bool) =>
      let result := hintedState s [] steps
      run (if p then run result.1 (grouped result.2) else result.1)
        ((if r then [] else result.2) ++ later)
    recover a pa ra = recover b pb rb := by
  exact (hintedRecovery s a later pa ra ha).trans
    ((congrArg (fun xs => run s (xs ++ later)) same).trans
      (hintedRecovery s b later pb rb hb).symm)

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

/-- Successful close, after the previous worker has joined. The size input
    counts encoded logical bytes of the active frames, excluding padding. -/
theorem boundedClose (s : Values) (sealed active later : List Change)
    (encoded budget : Nat) :
    let base := run s (grouped sealed)
    let retained := if encoded > budget then 0 else encoded
    let tree := if encoded > budget then run base (grouped active) else base
    let log := if encoded > budget then [] else active
    retained ≤ budget ∧ run tree (log ++ later) = run s (sealed ++ active ++ later) := by
  have step (a : Values) (xs ys : List Change) :
      run a (xs ++ ys) = run (run a xs) ys := List.foldl_append
  by_cases h : encoded > budget
  · simp [h, grouped_eq, step]
  · simp [h, grouped_eq, step, Nat.le_of_not_gt h]

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

/-- Path warming may change the pool and its eviction history, while
    resolution against the same immutable base remains observationally equal. -/
theorem warmedPathsExact (file : PageFile) (lim : Limit) (paths : List (List Access))
    (queries : List Access) {α : Type} (resolve : PageFile → α) :
    resolve (cachedFile file lim (paths.flatten ++ queries)) =
      resolve (cachedFile file lim queries) := by
  rw [cachedFile_eq, cachedFile_eq]

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

theorem lookupBudgetsEqual (file : PageFile) (payload extent : Limit)
    (paths queries : List Access) :
    cachedFile file payload queries = cachedFile file extent (paths ++ queries) := by
  rw [cachedFile_eq, cachedFile_eq]

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

/-- A stream of validated reachable frames. Abort before any eviction. -/
def fillLive (lim : Limit) (pool : Pool) : Pool → Option Pool
  | [] => some pool
  | f :: fs =>
    if pool.length < lim.pages ∧ used pool + f.charge ≤ lim.bytes
    then fillLive lim (enqueue lim f pool) fs else none

theorem fillLiveExact (lim : Limit) (pool frames : Pool)
    (pages : (pool ++ frames).length ≤ lim.pages)
    (bytes : used (pool ++ frames) ≤ lim.bytes) :
    fillLive lim pool frames = some (pool ++ frames) := by
  induction frames generalizing pool with
  | nil => simp [fillLive]
  | cons f fs ih =>
    have count : pool.length < lim.pages := by simp at pages; omega
    have size : used pool + f.charge ≤ lim.bytes := by
      simp [used] at bytes ⊢
      omega
    have keep : enqueue lim f pool = pool ++ [f] := by
      cases pool with
      | nil => rfl
      | cons a as => rw [enqueue]; simp only [count, size, and_self, ite_true]
    rw [fillLive]
    simp only [count, size, and_self, ite_true, keep]
    simpa using ih (pool ++ [f]) (by simpa using pages) (by simpa using bytes)

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

/-- Repeated preparations with independently interrupted prefix writes.
    Each complete segment is replayed over its own zero-filled spare. -/
theorem repeatedSpareReplay (limit hint : Nat) (fits : hint ≤ limit)
    (segments : List (Nat × List Nat))
    (valid : ∀ x ∈ segments, x.1 ≤ 2 * hint ∧ (fixedDigits x.2).length ≤ 2 * limit) :
    segments.flatMap (fun x =>
      let spare := List.replicate x.1 0 ++ (List.replicate (2 * limit) 0).drop x.1
      fixedRead (fixedDigits x.2 ++ spare.drop (fixedDigits x.2).length)) =
    segments.flatMap Prod.snd := by
  induction segments with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨cut,room⟩ := valid x (by simp)
    have head := (preparedPrefixHandoff limit hint x.1 0 [] x.2 fits cut room).2
    simp only [List.flatMap_cons, head, ih (fun y hy => valid y (by simp [hy]))]

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

/-- Reserving blocks in a fresh, zero-extended file preserves its
    logical bytes. Allocation metadata is outside the replay model. -/
theorem reservedSpareReplay (limit : Nat) (log : List Nat)
    (room : (fixedDigits log).length ≤ 2 * limit) :
    fixedRead (fixedDigits log ++
      (List.replicate (2 * limit) 0).drop (fixedDigits log).length) = log := by
  simpa using (preparedPrefixHandoff limit 0 0 0 [] log (Nat.zero_le _) (by omega) room).2

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

def escapeDigit (b : Nat) : List Nat :=
  if b = 0 then [255,1] else if b = 255 then [255,2] else [b]

-- Projection on valid nonzero prefixes. A final unmatched marker emits nothing.
def unescape : Bool → List Nat → List Nat
  | _, [] => []
  | true, d :: ds => (if d = 1 then 0 else 255) :: unescape false ds
  | false, d :: ds => if d = 255 then unescape true ds else d :: unescape false ds

theorem escapedPrefix (xs tail : List Nat) :
    unescape false (xs.flatMap escapeDigit ++ tail) = xs ++ unescape false tail := by
  induction xs with
  | nil => simp
  | cons b bs ih =>
    by_cases z : b = 0
    · simp [escapeDigit, z, unescape, ih]
    by_cases f : b = 255
    · simp [escapeDigit, f, unescape, ih]
    simp [escapeDigit, z, f, unescape, ih]

theorem escapedCut (xs : List Nat) :
    unescape false (xs.flatMap escapeDigit ++ [255]) = xs := by
  simp [escapedPrefix, unescape]

theorem escapedBounds (xs : List Nat) :
    0 ∉ xs.flatMap escapeDigit ∧ (xs.flatMap escapeDigit).length ≤ 2 * xs.length := by
  induction xs with
  | nil => simp
  | cons b bs ih =>
    have h : 0 ∉ escapeDigit b ∧ (escapeDigit b).length ≤ 2 := by
      unfold escapeDigit
      by_cases z : b = 0 <;> by_cases f : b = 255 <;> simp [z,f] <;> omega
    simp only [List.flatMap_cons,List.mem_append,List.length_append,List.length_cons]
    exact ⟨fun m => m.elim h.1 ih.1, by omega⟩

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

/-- Two physical bytes per unit. A forecast affects preparation only;
    an observed ratio is not a bound on the next encoded frame. -/
def scaledPrefix (limit logical physical : Nat) : Nat :=
  if logical = 0 then limit
  else min limit ((limit * physical + (2 * logical - 1)) / (2 * logical))

theorem scaledPrefixBound (limit logical physical : Nat) :
    scaledPrefix limit logical physical ≤ limit := by
  unfold scaledPrefix
  split
  · exact Nat.le_refl _
  · exact Nat.min_le_left _ _

/-- For a valid encoded prefix the scanner stops exactly at the
    padding, even when initialization was interrupted. -/
theorem escapedPadded (xs : List Nat) (n : Nat) :
    unescape false ((xs.flatMap escapeDigit ++ List.replicate n 0).takeWhile
      (fun b => b != 0)) = xs := by
  have take (ys : List Nat) (h : 0 ∉ ys) :
      (ys ++ List.replicate n 0).takeWhile (fun b => b != 0) = ys := by
    induction ys with
    | nil => cases n <;> simp [List.replicate_succ]
    | cons y ys ih =>
      simp only [List.mem_cons, not_or] at h
      simp [Ne.symm h.1, ih h.2]
  rw [take _ (escapedBounds xs).1]
  simpa [unescape] using escapedPrefix xs []

theorem scaledSpareReplay (limit logical physical written : Nat)
    (xs : List Nat)
    (cut : written ≤ 2 * scaledPrefix limit logical physical)
    (fits : xs.length ≤ limit) :
    let spare := List.replicate written 0 ++ (List.replicate (2 * limit) 0).drop written
    let data := xs.flatMap escapeDigit
    written ≤ 2 * limit ∧ data.length ≤ 2 * limit ∧
    unescape false ((data ++ spare.drop data.length).takeWhile (fun b => b != 0)) = xs := by
  have h := scaledPrefixBound limit logical physical
  have len := (escapedBounds xs).2
  dsimp only
  refine ⟨by omega, by omega, ?_⟩
  rw [primeRangeEmpty (2 * limit) written (by omega), List.drop_replicate]
  exact escapedPadded xs _

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

def spareDemand (cap frame after : Nat) :=
  min cap ((after - (cap / frame - 1)) * frame)

theorem noUnusedSpare (cap frame after : Nat)
    (fits : after + 1 ≤ cap / frame) :
    spareDemand cap frame after = 0 := by
  have h : after - (cap / frame - 1) = 0 := by omega
  simp [spareDemand,h]

theorem hintedSpareReplay (cap frame after logical physical written : Nat)
    (xs : List Nat)
    (cut : written ≤ 2 * scaledPrefix (spareDemand cap frame after) logical physical)
    (fits : xs.length ≤ cap) :
    let spare := List.replicate written 0 ++ (List.replicate (2 * cap) 0).drop written
    let data := xs.flatMap escapeDigit
    written ≤ 2 * cap ∧ data.length ≤ 2 * cap ∧
    unescape false ((data ++ spare.drop data.length).takeWhile (fun b => b != 0)) = xs := by
  have bound : spareDemand cap frame after ≤ cap := Nat.min_le_left _ _
  have h := scaledPrefixBound (spareDemand cap frame after) logical physical
  have len := (escapedBounds xs).2
  dsimp only
  refine ⟨by omega, by omega, ?_⟩
  rw [primeRangeEmpty (2 * cap) written (by omega), List.drop_replicate]
  exact escapedPadded xs _

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions.MVCC

def conflictFlag (a b : AccessHint) : Bool :=
  a.target == b.target || (a.lo ≤ b.target && b.target ≤ a.hi) ||
    (b.lo ≤ a.target && a.target ≤ b.hi)

def chooseOrdered : List AccessHint → Bool
  | [] => false
  | a :: rest => rest.any (conflictFlag a) || chooseOrdered rest

theorem independentPlan (xs : List AccessHint) :
    chooseOrdered xs = false ↔ xs.Pairwise (fun a b => ¬ incompatible a b) := by
  induction xs with
  | nil => simp [chooseOrdered]
  | cons a xs ih =>
    simp [chooseOrdered, ih, List.pairwise_cons, conflictFlag, incompatible, and_assoc]

def rangeProgram (f : Nat → Values → A → String × R) (q : RangeCommand A) : Program :=
  .read q.lo q.hi (fun view => .write (q.key, some (f q.key view q.arg).1) .done)

theorem rangeProgramSerial (f : Nat → Values → A → String × R)
    (s : Values) (qs : List (RangeCommand A)) :
    sequential s (qs.map (rangeProgram f)) = (rangeSerial f s qs).1 := by
  induction qs generalizing s with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons, sequential, rangeProgram, execute, rangeSerial]
    exact ih _

/-- The accepted command order must be the same. Scheduling hints may be stale.
    Grouped execution must still supply a certified admission trace. -/
theorem selectedRangeSerial (f : Nat → Values → A → String × R)
    (s final : Values) (qs : List (RangeCommand A)) (hints : List AccessHint)
    (valid : if chooseOrdered hints then
        final = run s (grouped (rangeStage f s [] qs).1)
      else ∃ events, AdmissionTrace s events final ∧
        (events.filterMap id).flatten = qs.map (rangeProgram f)) :
    final = (rangeSerial f s qs).1 := by
  split at valid
  · exact valid.trans (congrArg Prod.fst (orderedRanges f s [] qs))
  · obtain ⟨events, cert, order⟩ := valid
    rw [admissionSerial cert, order, rangeProgramSerial]

end PersistCollections.BPlusTree.Cow.Sessions.MVCC

namespace PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection

-- Fixed eligible backlog, no failures or new releases, full-sized batches.
-- The first signal can wake a sleeping collector. Later ticks need no signal.
def gatedDebt (limit batch : Nat) : Nat → Nat → Bool → Nat → Nat
  | 0, _, _, debt => debt
  | n + 1, remaining, wake, debt =>
    let removed := if !wake && remaining != 0 then 0 else min batch debt
    gatedDebt limit batch n (gateNext limit batch remaining wake (some removed))
      false (debt - removed)

theorem gateDrains (limit batch n remaining debt : Nat) (wake : Bool)
    (due : wake = true ∨ remaining = 0) :
    gatedDebt limit batch n remaining wake debt = debt - n * batch := by
  induction n generalizing remaining wake debt with
  | zero => simp [gatedDebt]
  | succ n ih =>
    have run : (!wake && remaining != 0) = false := by
      rcases due with h | h <;> simp [h]
    rw [gatedDebt]
    simp only [run, Bool.false_eq_true, ↓reduceIte, Nat.succ_mul]
    by_cases h : batch ≤ debt
    · rw [Nat.min_eq_left h, ih _ _ _ (Or.inr (by simp [gateNext, run]))]
      omega
    · have empty : ∀ k r w, gatedDebt limit batch k r w 0 = 0 := by
        intro k
        induction k with
        | zero => intros; rfl
        | succ k hk => intros; simp [gatedDebt, hk]
      rw [Nat.min_eq_right (by omega), Nat.sub_self, empty]
      omega

end PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection

namespace PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection

-- For eligible single-block entries, the checked subtractions precede
-- allocation. The usize conversion clamps room to the machine maximum.
def fitsHistory (tail ceiling limit wordMax payload index : Nat) : Prop :=
  tail + 52 ≤ ceiling ∧
  let cap := min limit (min (ceiling - tail - 52) wordMax)
  payload ≤ cap ∧ index ≤ cap - payload

theorem fitsHistoryExact (tail ceiling limit wordMax payload index : Nat)
    (machine : limit ≤ wordMax) :
    fitsHistory tail ceiling limit wordMax payload index ↔
    payload + index ≤ limit ∧ tail + payload + index + 52 ≤ ceiling := by
  unfold fitsHistory
  dsimp
  omega

theorem fitsHistoryRead (prior payload index footer suffix : List UInt8)
    (ceiling limit wordMax : Nat) (machine : limit ≤ wordMax)
    (size : footer.length = 52)
    (fits : fitsHistory prior.length ceiling limit wordMax payload.length index.length) :
    let span := payload.length + index.length + 52
    prior.length + span ≤ ceiling ∧
      inlineRead (prior ++ payload ++ index ++ footer ++ suffix)
        (prior.length + span) span index.length = (payload, index) := by
  have h := (fitsHistoryExact _ _ _ _ _ _ machine).mp fits
  refine ⟨by omega, ?_⟩
  have read := inlineExact prior payload index footer suffix size
  simp only [size] at read
  exact read

end PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection

namespace PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection

-- State can change at every publication, even for identical segments.
-- No assumption that placements are a function of the segment alone.
theorem groupPlacementTrace {State : Type}
    (encode : Segment → List UInt8 × List UInt8)
    (decode : List UInt8 × List UInt8 → Segment)
    (roundtrip : ∀ x, decode (encode x) = x)
    (inside : State → Segment → Bool) (prior : State → List UInt8)
    (footer : List UInt8) (size : footer.length = 52)
    (trace : List (State × Segment)) :
    trace.map (fun (st, seg) => placed encode decode (inside st) (prior st) footer seg) =
      trace.map Prod.snd := by
  apply List.map_congr_left
  rintro ⟨st, seg⟩ _
  have read := inlineExact (prior st) (encode seg).1 (encode seg).2 footer [] size
  simp only [List.append_nil, size] at read
  simp only [placed, read, ite_self, roundtrip]

end PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection

namespace PersistCollections.BPlusTree.Cow.Sessions.MVCC

-- Nanosecond budgets, not wall-clock guarantees. Share is the last
-- publication duration divided by the group limit, or zero on fallback.
def burstDeadline (base cap share : Nat) (prev : Option Nat) (now : Nat)
    (conflict second : Bool) : Nat :=
  let initial := admissionBudget (if conflict then 0 else min base cap) prev now
  if initial = 0 then 0 else if second then min cap (max initial share) else initial

theorem burstBound (base cap share : Nat) (prev : Option Nat) (now : Nat)
    (conflict second : Bool) :
    let initial := admissionBudget (if conflict then 0 else min base cap) prev now
    let budget := burstDeadline base cap share prev now conflict second
    initial ≤ budget ∧ budget ≤ cap ∧ (initial = 0 → budget = 0) ∧
      (second = false → budget = initial) := by
  have h := admissionBound (if conflict then 0 else min base cap) prev now
  have le : (if conflict then 0 else min base cap) ≤ cap := by split <;> omega
  have aux (x : Nat) (hx : x ≤ cap) :
      let y := if x = 0 then 0 else if second then min cap (max x share) else x
      x ≤ y ∧ y ≤ cap ∧ (x = 0 → y = 0) ∧ (second = false → y = x) := by
    by_cases hz : x = 0
    · simp [hz]
    · cases second <;> simp [hz, hx] <;> omega
  exact aux _ (Nat.le_trans h le)

end PersistCollections.BPlusTree.Cow.Sessions.MVCC

namespace PersistCollections.BPlusTree.Cow.Sessions

-- The observer compares page numbers of the first and last byte,
-- not the exclusive end (which may be the next page boundary).
theorem leafSpanOnePage (tail size unit : Nat) (u : 0 < unit)
    (s : 0 < size) (fits : size ≤ unit) :
    let start := tail + leafGap tail size unit
    start / unit = (start + size - 1) / unit := by
  let start := tail + leafGap tail size unit
  have room : start % unit + size ≤ unit := (leafContained tail size unit u s).2.1 fits
  have low : start / unit ≤ (start + size - 1) / unit := divMonotone (by omega)
  have high : (start + size - 1) / unit < start / unit + 1 := by
    rw [Nat.div_lt_iff_lt_mul u, Nat.add_mul, Nat.one_mul, Nat.mul_comm (start / unit)]
    have splitStart := Nat.div_add_mod start unit
    omega
  change start / unit = (start + size - 1) / unit
  omega

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

-- Each event supplies (earned bytes, gap to the next physical unit).
-- This bound does not depend on the intervening branch/manifest offsets.
def spendPadding (remaining credit : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (earn, gap) :: xs =>
    let available := credit + min earn (remaining - credit)
    let paid := if gap ≤ available then gap else 0
    paid + spendPadding (remaining - paid) (available - paid) xs

theorem paddingCreditBound (xs : List (Nat × Nat)) (remaining credit : Nat)
    (valid : credit ≤ remaining) :
    spendPadding remaining credit xs ≤ remaining ∧
    spendPadding remaining credit xs ≤ credit + (xs.map Prod.fst).sum := by
  induction xs generalizing remaining credit with
  | nil => simp [spendPadding]
  | cons entry xs ih =>
    obtain ⟨earn, gap⟩ := entry
    let available := credit + min earn (remaining - credit)
    let paid := if gap ≤ available then gap else 0
    have within : available ≤ remaining := by unfold available; omega
    have cost : paid ≤ available := by unfold paid; split <;> omega
    have funds : available ≤ credit + earn := by unfold available; omega
    have next := ih (remaining - paid) (available - paid) (by omega)
    simp only [spendPadding, List.map_cons, List.sum_cons]
    change paid + spendPadding (remaining - paid) (available - paid) xs ≤ remaining ∧
      paid + spendPadding (remaining - paid) (available - paid) xs ≤
        credit + (earn + (xs.map Prod.fst).sum)
    omega

theorem paddingCapped (xs : List (Nat × Nat)) (cap : Nat) :
    spendPadding cap 0 xs ≤ min cap (xs.map Prod.fst).sum := by
  have h := paddingCreditBound xs cap 0 (Nat.zero_le _)
  omega

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions.PinnedResults

-- The hint is skipped when the clipped width vanishes. A record no
-- longer than the speculative width is covered even across a boundary.
def prefixWidth (published address width : Nat) := min (published - address) width

theorem prefixWithin (published address width : Nat)
    (sent : 0 < prefixWidth published address width) :
    address + prefixWidth published address width ≤ published ∧
      prefixWidth published address width ≤ width := by
  unfold prefixWidth at *
  omega

theorem prefixCovers (published address width size : Nat)
    (complete : address + size ≤ published) (fits : size ≤ width) :
    size ≤ prefixWidth published address width := by
  unfold prefixWidth
  omega

theorem prefixReads {K V : Type} [DecidableEq K]
    (source : K → Option V) (load : Nat → K → Option V)
    (same : ∀ h k, load h k = source k) (c : Entries K V)
    (ok : exactFor source c) (rs : List (Request K × Nat × Bool))
    (published width : Nat) :
    pageReads load c (rs.map (fun r =>
      (r.1, prefixWidth published r.2.1 width, r.2.2))) =
    rs.map (fun r => source r.1.key) := by
  rw [pageReadsExact source load same c ok, List.map_map]
  rfl

end PersistCollections.BPlusTree.Cow.Sessions.PinnedResults

namespace PersistCollections.BPlusTree.Cow.Sessions.PinnedResults

-- Half-open page intervals, sorted by starting page. Folding one overlap
-- or adjacency into the current run neither loses nor adds pages.
theorem mergeHintCover (a b c d page : Nat) (ordered : a ≤ c) (touch : c ≤ b) :
    (a ≤ page ∧ page < max b d) ↔ (a ≤ page ∧ page < b) ∨ (c ≤ page ∧ page < d) := by
  omega

-- Expand only for the specification. Rust emits one range per kept run.
def hintPages (runs : List (Nat × Nat)) : List Nat :=
  runs.flatMap fun r => List.range' r.1 (r.2 - r.1)

def cappedHints (budget : Nat) : List (Nat × Nat) → List Nat
  | [] => []
  | (a,b) :: rs =>
    let charged := min (b-a) budget
    List.range' a charged ++ cappedHints (budget - charged) rs

theorem takeHintRange (a n k : Nat) :
    (List.range' a n).take k = List.range' a (min n k) := by
  induction n generalizing a k with
  | zero => simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [show min (n+1) (k+1) = min n k + 1 by omega]
      simp [List.range', ih]

theorem cappedHintsExact (runs : List (Nat × Nat)) (budget : Nat) :
    cappedHints budget runs = (hintPages runs).take budget := by
  induction runs generalizing budget with
  | nil => simp [cappedHints, hintPages]
  | cons r rs ih =>
    obtain ⟨a,b⟩ := r
    rw [cappedHints]
    change List.range' a _ ++ _ =
      (List.range' a (b-a) ++ hintPages rs).take budget
    rw [ih, takeAcross, List.length_range', takeHintRange]
    rw [show budget - min (b-a) budget = budget - (b-a) by omega]

theorem cappedHintsBound (runs : List (Nat × Nat)) (budget : Nat)
    (disjoint : (hintPages runs).Nodup) :
    (cappedHints budget runs).length ≤ budget ∧ (cappedHints budget runs).Nodup := by
  rw [cappedHintsExact]
  exact ⟨by rw [List.length_take]; omega, disjoint.take⟩

end PersistCollections.BPlusTree.Cow.Sessions.PinnedResults

namespace PersistCollections.BPlusTree.Cow.Sessions.PinnedResults

def plannedHints (runs : List (Nat × Nat)) (budget minimum : Nat) : List Nat :=
  let pages := cappedHints budget runs
  if pages.length < minimum then [] else pages

theorem plannedHintsBound (runs : List (Nat × Nat)) (budget minimum : Nat)
    (disjoint : (hintPages runs).Nodup) :
    let out := plannedHints runs budget minimum
    out.Nodup ∧ out.length ≤ budget ∧ (out = [] ∨ minimum ≤ out.length) := by
  have h := cappedHintsBound runs budget disjoint
  unfold plannedHints
  dsimp only
  split
  · simp
  · exact ⟨h.2, h.1, Or.inr (by omega)⟩

theorem plannedReads {K V : Type} [DecidableEq K]
    (source : K → Option V) (load : List Nat → K → Option V)
    (same : ∀ h k, load h k = source k) (c : Entries K V)
    (ok : exactFor source c) (rs : List (Request K × List (Nat × Nat) × Bool))
    (budget minimum : Nat) :
    pageReads load c (rs.map (fun r =>
      (r.1, plannedHints r.2.1 budget minimum, r.2.2))) =
    rs.map (fun r => source r.1.key) := by
  rw [pageReadsExact source load same c ok, List.map_map]
  rfl

end PersistCollections.BPlusTree.Cow.Sessions.PinnedResults

namespace PersistCollections.BPlusTree.Cow.Sessions.PinnedResults

/-- After priming the first batch, issue the successor's plan before each read.
    No speculative access across the end of a pass. -/
def lookahead {α : Type} : List (α × List Nat) → List (α × List Nat)
  | [] => []
  | (a, _) :: rest => (a, (rest.head?.map Prod.snd).getD []) :: lookahead rest

theorem lookaheadOnce {α : Type} (xs : List (α × List Nat)) :
    (xs.head?.map Prod.snd).getD [] :: (lookahead xs).map Prod.snd =
      xs.map Prod.snd ++ [[]] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x
    simp only [lookahead, List.map_cons, List.cons_append]
    exact congrArg (List.cons _) ih

theorem lookaheadBudget (xs : List (List Nat)) (limit : Nat)
    (bounded : ∀ x ∈ xs, x.length ≤ limit) :
    ∀ x ∈ xs, ∀ y ∈ [] :: xs, (x ++ y).length ≤ 2 * limit := by
  intro x hx y hy
  have a := bounded x hx
  have b : y.length ≤ limit := by
    rcases List.mem_cons.mp hy with rfl | h
    · simp
    · exact bounded y h
  rw [List.length_append]
  omega

theorem lookaheadReads {K V : Type} [DecidableEq K]
    (source : K → Option V) (load : List Nat → K → Option V)
    (same : ∀ h k, load h k = source k) (c : Entries K V)
    (ok : exactFor source c) (xs : List ((Request K × Bool) × List Nat)) :
    pageReads load c ((lookahead xs).map (fun r => (r.1.1, r.2, r.1.2))) =
      xs.map (fun r => source r.1.1.key) := by
  rw [pageReadsExact source load same c ok, List.map_map]
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [lookahead, List.map_cons, Function.comp_apply, ih]

end PersistCollections.BPlusTree.Cow.Sessions.PinnedResults

namespace PersistCollections.BPlusTree.Cow.Sessions.PinnedResults

/-- Requests are indexed by occurrence, so repeated keys retain all positions.
    toInput maps a sorted position to its original slot. -/
theorem batchScatter {K V : Type} {n : Nat}
    (keys : Fin n → K) (source : K → Option V)
    (toInput toSorted : Fin n → Fin n)
    (inverse : ∀ i, toInput (toSorted i) = i)
    (read : Fin n → Option V)
    (stable : ∀ j, read j = source (keys (toInput j))) :
    (fun i => read (toSorted i)) = (fun i => source (keys i)) := by
  funext i
  rw [stable, inverse]

end PersistCollections.BPlusTree.Cow.Sessions.PinnedResults

namespace PersistCollections.BPlusTree.Cow.Sessions.Postings

/-- Natural ranks encode the total display order, with ID breaking ties. -/
def combine (all : Bool) : List Nat → List Nat → List Nat
  | [], ys => if all then [] else ys
  | x :: xs, [] => if all then [] else x :: xs
  | x :: xs, y :: ys =>
    if x = y then x :: combine all xs ys
    else if x < y then
      let tail := combine all xs (y :: ys)
      if all then tail else x :: tail
    else
      let tail := combine all (x :: xs) ys
      if all then tail else y :: tail
termination_by xs ys => xs.length + ys.length

theorem lowerLeft (all : Bool) (x : Nat) (xs ys : List Nat)
    (h : ∀ y ∈ ys, x < y) :
    combine all (x :: xs) ys =
      if all then combine all xs ys else x :: combine all xs ys := by
  cases ys with
  | nil => cases xs <;> cases all <;> simp [combine]
  | cons y ys =>
    have lt := h y (by simp)
    rw [combine]
    simp [Nat.ne_of_lt lt, lt]

theorem lowerRight (all : Bool) (y : Nat) (xs ys : List Nat)
    (h : ∀ x ∈ xs, y < x) :
    combine all xs (y :: ys) =
      if all then combine all xs ys else y :: combine all xs ys := by
  cases xs with
  | nil => cases all <;> simp [combine]
  | cons x xs =>
    have lt := h x (by simp)
    rw [combine]
    simp [Ne.symm (Nat.ne_of_lt lt), Nat.not_lt.mpr (Nat.le_of_lt lt)]

theorem combineExact (all : Bool) (p q : Nat → Bool) (xs : List Nat)
    (ordered : xs.Pairwise (· < ·)) :
    combine all (xs.filter p) (xs.filter q) =
    xs.filter (fun x => if all then p x && q x else p x || q x) := by
  induction xs with
  | nil => simp [combine]
  | cons x xs ih =>
    obtain ⟨lt, sorted⟩ := List.pairwise_cons.mp ordered
    have left := lowerLeft all x (xs.filter p) (xs.filter q)
      (fun y hy => lt y (List.mem_filter.mp hy).1)
    have right := lowerRight all x (xs.filter p) (xs.filter q)
      (fun y hy => lt y (List.mem_filter.mp hy).1)
    have both : combine all (x :: xs.filter p) (x :: xs.filter q) =
        x :: combine all (xs.filter p) (xs.filter q) := by rw [combine]; simp
    specialize ih sorted
    cases all <;> cases hp : p x <;> cases hq : q x <;>
      simp [hp, hq, left, right, both, ih]

theorem prefixExact (all : Bool) (p q : Nat → Bool) (xs : List Nat)
    (ordered : xs.Pairwise (· < ·)) (n : Nat) :
    let hits := combine all (xs.filter p) (xs.filter q)
    let expected := xs.filter (fun x => if all then p x && q x else p x || q x)
    (hits.length, hits.take n) = (expected.length, expected.take n) := by
  rw [combineExact all p q xs ordered]

end PersistCollections.BPlusTree.Cow.Sessions.Postings

namespace PersistCollections.BPlusTree.Cow.Sessions.Postings

/-- Both union and intersection may skip the second range for identical tags. -/
theorem sameTag (all : Bool) (xs : List Nat) :
    combine all xs xs = xs := by
  induction xs with
  | nil => cases all <;> simp [combine]
  | cons x xs ih => rw [combine]; simp [ih]

/-- The remaining union tail contributes its entire length but only the
    unfilled prefix slots need to be copied into the answer. -/
theorem finishPrefix (n : Nat) (seen rest : List Nat) :
    (seen.length + rest.length, seen.take n ++ rest.take (n - (seen.take n).length)) =
    ((seen ++ rest).length, (seen ++ rest).take n) := by
  rw [List.length_append, takeAcross, List.length_take]
  have h : n - min n seen.length = n - seen.length := by omega
  rw [h]

end PersistCollections.BPlusTree.Cow.Sessions.Postings

namespace PersistCollections.BPlusTree.Cow.Sessions.Postings

/-- The synthetic registration layout reserves separate body/request keys
    and a 32-bit item suffix for each compound posting bucket. -/
theorem registrationKeys (id other bucket otherBucket : Nat)
    (hi : id < 2^32) (ho : other < 2^32) (hb : bucket < 256) :
    let slot := 2^48 + bucket * 2^32 + id
    id < 2^40 + other ∧ 2^40 + other < slot ∧ slot < 2^63 ∧
    (slot = 2^48 + otherBucket * 2^32 + other ↔ bucket = otherBucket ∧ id = other) := by
  dsimp
  omega

end PersistCollections.BPlusTree.Cow.Sessions.Postings

namespace PersistCollections.BPlusTree.Cow.Sessions

theorem requestPreserved (s : Values) (k : Nat) (xs : List Change)
    (fresh : k ∉ xs.map Prod.fst) : run s xs k = s k := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at fresh
    change run (put s x) xs k = s k
    rw [ih _ fresh.2]
    simp [put, fresh.1]

/-- A complete frame installs its request marker. A torn prefix leaves
    the previous marker unchanged. Posting keys must not alias the marker. -/
theorem registrationMarker (s : Values) (body : Change) (k : Nat) (v : String)
    (postings : List Change) (fresh : k ∉ postings.map Prod.fst)
    (decode : List UInt8 → Option (List Change)) (frame : List UInt8)
    (valid : decode frame = some (body :: (k, some v) :: postings)) (cut : Nat) :
    (atomicRows decode frame.length (frame.take cut)).map (fun xs => run s xs k) =
    some (if cut < frame.length then s k else some v) := by
  rw [atomicFrameCut decode frame _ cut valid]
  split
  · rfl
  · change some (run (put (put s body) (k, some v)) postings k) = _
    rw [requestPreserved _ _ _ fresh]
    simp [put]

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions.PinnedResults

/-- A cache valid for this generation agrees with the sequential history
    after any schedule of checkpoint decisions, including lookup misses. -/
theorem cycleReads {H : Type} (s : Values) (steps : List (List Change × Bool))
    (load : H → Values) (c : Entries Nat String)
    (rs : List (Request Nat × H × Bool)) :
    let state := hintedState s [] steps
    let view := run state.1 state.2
    (∀ h k, load h k = view k) → exactFor view c →
    pageReads load c rs = rs.map (fun r => run s (steps.flatMap Prod.fst) r.1.key) := by
  intro state view same ok
  rw [pageReadsExact view load same c ok]
  have eq : view = run s (steps.flatMap Prod.fst) := by
    simpa [view, state] using hintedCheckpointExact s [] steps
  rw [eq]

end PersistCollections.BPlusTree.Cow.Sessions.PinnedResults

namespace PersistCollections.BPlusTree.Cow.Sessions.PinnedResults

/-- Only prior successful requests are supplied in observed. Count repeated
    attempts against the limit. This bounds requests, not page faults. -/
theorem observedWarmup {H : Type} (source : Values) (load : H → Values)
    (same : ∀ h k, load h k = source k) (c : Entries Nat String)
    (ok : exactFor source c) (observed queries : List (Request Nat × H × Bool))
    (limit : Nat) :
    let warm := observed.take limit
    warm.length ≤ limit ∧ (∀ r ∈ warm, r ∈ observed) ∧
    (pageReads load c (warm ++ queries)).drop warm.length =
      pageReads load c queries := by
  intro warm
  refine ⟨by simp [warm]; omega, fun r hr => List.mem_of_mem_take hr, ?_⟩
  rw [pageReadsExact source load same c ok, pageReadsExact source load same c ok,
      List.map_append]
  simp

end PersistCollections.BPlusTree.Cow.Sessions.PinnedResults

namespace PersistCollections.BPlusTree.Cow.Sessions.PinnedResults

theorem sparseIndex (i n size : Nat) (hi : i < n) (hn : n ≤ size) :
    i * size / n < size := by
  have hn0 : 0 < n := by omega
  rw [Nat.div_lt_iff_lt_mul hn0, Nat.mul_comm size n]
  exact Nat.mul_lt_mul_of_pos_right hi (by omega)

def sparseKeys {α : Type} (xs : List α) (limit : Nat) : List α :=
  let n := min limit xs.length
  (List.finRange n).map fun i =>
    xs[i.val * xs.length / n]'(sparseIndex i.val n xs.length i.isLt (Nat.min_le_right _ _))

theorem sparseBound {α : Type} (xs : List α) (limit : Nat) :
    (sparseKeys xs limit).length ≤ limit ∧ ∀ x ∈ sparseKeys xs limit, x ∈ xs := by
  constructor
  · simp [sparseKeys]; omega
  · intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact List.getElem_mem _

end PersistCollections.BPlusTree.Cow.Sessions.PinnedResults

namespace PersistCollections.BPlusTree.Cow.Sessions.PinnedResults

/-- Positive body hits survive insert-only growth and a subsequent checkpoint.
    A missing key is deliberately never retained across generations. -/
theorem retainedInsert (s : Values) (c : Entries Nat String) (rows : List Change)
    (ok : exactFor s c) (positive : ∀ k, c k ≠ some none)
    (fresh : ∀ k, k ∈ rows.map Prod.fst → s k = none) :
    exactFor (run s rows) c := by
  intro k v hit
  have absent : k ∉ rows.map Prod.fst := by
    intro h
    have eq := (ok k v hit).trans (fresh k h)
    exact positive k (eq ▸ hit)
  rw [requestPreserved _ _ _ absent]
  exact ok k v hit

theorem retainedCheckpoint (s : Values) (c : Entries Nat String) (rows : List Change)
    (ok : exactFor s c) (positive : ∀ k, c k ≠ some none)
    (fresh : ∀ k, k ∈ rows.map Prod.fst → s k = none)
    (r : Request Nat) :
    probe (run s (grouped rows)) c r = run s rows r.key := by
  rw [grouped_eq]
  exact probeExact _ _ (fun _ => rfl) c (retainedInsert s c rows ok positive fresh) r

end PersistCollections.BPlusTree.Cow.Sessions.PinnedResults

namespace PersistCollections.BPlusTree.Cow.Sessions.PinnedResults

/-- A sweep moves hot entries behind the original queue with hits reset.
    Once the original queue is exhausted the next entry is always cold. -/
def clockSkip : List (Nat × Nat) → Nat
  | [] => 0
  | (_, hits) :: xs => if 2 ≤ hits then clockSkip xs + 1 else 0

theorem clockBound (xs : List (Nat × Nat)) : clockSkip xs + 1 ≤ xs.length + 1 := by
  induction xs with
  | nil => simp [clockSkip]
  | cons x xs ih =>
    cases x
    simp only [clockSkip, List.length_cons]
    split <;> omega

/-- Regardless of rotations, evicting a victim only removes a cached value. -/
theorem clockRead (s : Values) (c : Entries Nat String) (ok : exactFor s c)
    (victim : Nat) (r : Request Nat) :
    probe s (fun k => if k = victim then none else c k) r = s r.key := by
  apply probeExact s s (fun _ => rfl)
  intro k v hit
  change (if k = victim then none else c k) = some v at hit
  split at hit
  · contradiction
  · exact ok k v hit

end PersistCollections.BPlusTree.Cow.Sessions.PinnedResults

namespace PersistCollections.BPlusTree.Cow.Sessions.PinnedResults

/-- Beyond bootstrap, both traces sample strictly before the current batch.
    Random ranks are scaled by the high half of a full-width product. -/
theorem historyTraceRange (cycle offset word : Nat) (hc : 0 < cycle)
    (ho : offset < 144) (hw : word < 2^64) :
    (cycle - 1) * 72 + offset < cycle * 144 ∧
    word * (cycle * 144) / 2^64 < cycle * 144 := by
  constructor
  · omega
  · rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm (cycle * 144)]
    exact Nat.mul_lt_mul_of_pos_right hw (by omega)

end PersistCollections.BPlusTree.Cow.Sessions.PinnedResults

namespace PersistCollections.BPlusTree.Cow.Sessions.PinnedResults

/-- A nonempty seed makes historical, current and absent probes disjoint
    from the first cycle onward. The absent range stays in the body domain. -/
theorem seededTraceRange (base cycle offset word : Nat) (hb : 144 ≤ base)
    (cap : base ≤ 2^32 - 864) (hc : cycle < 6) (ho : offset < 144)
    (hw : word < 2^64) :
    let hi := base + cycle * 144
    (cycle - 1) * 72 + offset < hi ∧
    word * hi / 2^64 < hi ∧
    hi + offset < base + 864 ∧ base + 864 + offset < 2^40 := by
  intro hi
  refine ⟨by omega, ?_, by omega, by omega⟩
  rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm hi]
  exact Nat.mul_lt_mul_of_pos_right hw (by omega)

end PersistCollections.BPlusTree.Cow.Sessions.PinnedResults

namespace PersistCollections.BPlusTree.Cow.Sessions.PinnedResults

/-- The exclusive end bounds only the item namespace. Higher namespaces
    remain searchable, including request markers and posting keys. -/
def bodyBound (s : Values) (limit stop : Nat) : Prop :=
  ∀ k, k < limit → stop ≤ k → s k = none

theorem bodyBoundUpdate (s : Values) (limit stop id : Nat) (v : String)
    (rest : List Change) (ok : bodyBound s limit stop)
    (other : ∀ k ∈ rest.map Prod.fst, limit ≤ k) :
    bodyBound (run s ((id, some v) :: rest)) limit (max stop (id+1)) := by
  intro k lo hi
  change run (put s (id, some v)) rest k = none
  have outside : k ∉ rest.map Prod.fst := fun h => (Nat.not_le.mpr lo) (other k h)
  rw [requestPreserved _ _ _ outside]
  simp [put, show k ≠ id by omega, ok k lo (by omega)]

theorem bodyBoundRead (s : Values) (limit stop k : Nat) (ok : bodyBound s limit stop) :
    (if k < limit ∧ stop ≤ k then none else s k) = s k := by
  split
  · exact (ok k (by omega) (by omega)).symm
  · rfl

end PersistCollections.BPlusTree.Cow.Sessions.PinnedResults

namespace PersistCollections.BPlusTree.Cow.Sessions

/-- Model the validated leaf as borrowed payloads. Searching produces an
    optional slot; an invalid slot also maps to absence in both expressions. -/
theorem copySelected {A B : Type} (rows : List A) (copy : A → B) (slot : Option Nat) :
    (slot.bind (fun i => rows[i]?)).map copy =
      slot.bind (fun i => (rows.map copy)[i]?) := by
  cases slot <;> simp

/-- The overlay takes priority. Only a miss requires a valid base lookup. -/
theorem binaryRedoRead {A : Type} (base : Values) (pending : List Change)
    (k : Nat) (rows : List A) (copy : A → String) (slot : Option Nat)
    (route : overlayAt k pending = none →
      slot.bind (fun i => (rows.map copy)[i]?) = base k) :
    (overlayAt k pending).getD ((slot.bind (fun i => rows[i]?)).map copy) =
    run base pending k := by
  rw [copySelected, ← overlayRun]
  cases h : overlayAt k pending with
  | none => exact route h
  | some _ => rfl

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

/-- Compose pinned prefix reads with the validated leaf decoder and Redo.
    The base path is needed only for a key absent from the live overlay. -/
theorem mappedRedoRead {A : Type} (file suffix : PageFile) (lim : Limit)
    (path : List (Address × Pool)) (valid : ∀ x ∈ path, Good file lim x.2)
    (leaf : List (Option DiskPage) → List A) (copy : A → String)
    (slot : Option Nat) (base : Values) (pending : List Change) (k : Nat)
    (route : overlayAt k pending = none →
      slot.bind (fun i => ((leaf (path.map (fun x => file[x.1]?.join))).map copy)[i]?) = base k) :
    let rows := leaf (path.map (fun x => readAt ((file ++ suffix).take file.length) x.2 x.1))
    (overlayAt k pending).getD ((slot.bind (fun i => rows[i]?)).map copy) =
      run base pending k := by
  rw [frozenMappingExact file suffix lim path valid leaf]
  exact binaryRedoRead base pending k _ copy slot route

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions.Retained

/-- Explicit setup and teardown around any group preserve subsequent reads,
    even when publications occur inside or after the group. -/
theorem eagerGroup (base : Values) (before group after : List Action) (key : Nat) :
    let read := fun (s : State) => (overlayAt key s.pending).getD (s.cached.getD s.base key)
    read ((before ++ [Action.retain] ++ group ++ [Action.release] ++ after).foldl step ⟨base, [], none⟩) =
      read ((before ++ group ++ after).foldl step ⟨base, [], none⟩) := by
  apply independent
  simp [List.filter_append, logicalOnly]

end PersistCollections.BPlusTree.Cow.Sessions.Retained

namespace PersistCollections.BPlusTree.Cow.Sessions

/-- After sequential registration the sampled body is visible, including
    the newest ID. Auxiliary writes live above all registered IDs. -/
theorem registeredProbe (s : Values) (i : Nat) (body : Nat → String)
    (aux : List Change) (prior : ∀ k < i, s k = some (body k))
    (separate : ∀ k ∈ aux.map Prod.fst, i < k) :
    let k := (i * 7919 + 17) % (i + 1)
    k ≤ i ∧ run s ((i, some (body i)) :: aux) k = some (body k) := by
  intro k
  have bound : k < i + 1 := Nat.mod_lt _ (by omega)
  refine ⟨by omega, ?_⟩
  change run (put s (i, some (body i))) aux k = _
  rw [requestPreserved _ _ _ (fun h => (Nat.not_lt_of_ge (Nat.le_of_lt_succ bound)) (separate k h))]
  by_cases eq : k = i
  · simp [put, eq]
  · simp [put, eq, prior k (by omega)]

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

/-- Committing disjoint registrations together defers each probe until the
    end of the group. Later writes must leave earlier body keys alone. -/
theorem groupedProbe (s : Values) (i : Nat) (body : Nat → String)
    (aux later : List Change) (prior : ∀ k < i, s k = some (body k))
    (separate : ∀ k ∈ aux.map Prod.fst, i < k)
    (future : ∀ k ∈ later.map Prod.fst, i < k) :
    let k := (i * 7919 + 17) % (i + 1)
    run s (((i, some (body i)) :: aux) ++ later) k = some (body k) := by
  intro k
  have h := registeredProbe s i body aux prior separate
  have bound : k ≤ i := h.1
  rw [show run s (((i, some (body i)) :: aux) ++ later) =
      run (run s ((i, some (body i)) :: aux)) later from List.foldl_append]
  rw [requestPreserved _ _ _ (fun hm => (Nat.not_lt_of_ge bound) (future k hm))]
  exact h.2

theorem groupRun (s : Values) (groups : List (List Change)) :
    run s groups.flatten = groups.foldl run s := by
  induction groups generalizing s with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.flatten_cons, List.foldl_cons]
    rw [show run s (g ++ gs.flatten) = run (run s g) gs.flatten from List.foldl_append]
    exact ih _

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

/-- At a completed registration boundary, any permitted checkpoint phase
    exposes exactly the sequentially acknowledged groups to reopened reads. -/
theorem acknowledgedReads (s : Values) (logs : List (List Change))
    (sealed live : List Change) (published removed spare : Bool)
    (commit : removed = true → published = true)
    (barrier : spare = true → removed = true) (keys : List Nat) :
    let base := joinedPublications s logs
    let root := if published then run base (grouped sealed) else base
    let recovered := if spare then run root (grouped live)
                     else run root ((if removed then [] else sealed) ++ live)
    keys.map recovered = keys.map ((logs ++ [sealed, live]).foldl run s) := by
  have h := (explicitCheckpointRecovery s logs sealed live [] 0
    published removed spare commit barrier).2
  rw [← groupRun]
  simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
  simp only [List.append_nil] at h
  exact congrArg (fun state : Values => keys.map state) h

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

/-- A complete payload+CRC read split at the validated length exposes
    exactly the original byte slices, regardless of buffered lookahead. -/
theorem coalescedFrame (payload crc ahead : List UInt8) (size : crc.length = 4) :
    let bytes := (payload ++ crc ++ ahead).take (payload.length + 4)
    (bytes.take payload.length, bytes.drop payload.length,
      (payload ++ crc ++ ahead).drop (payload.length + 4)) = (payload, crc, ahead) := by
  have len : payload.length + 4 = (payload ++ crc).length := by simp [size]
  rw [len]
  simp only [List.take_left, List.drop_left]

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

/-- The joined read-only barrier may cover a complete log. Any repair
    changes the file and must instead pass a post-repair barrier. -/
def overlapResult (decoded : Option Values) (early repair late directory : Bool) :
    Option Values :=
  if early && (!repair || late) && directory then decoded else none

theorem overlapPublication (decoded : Option Values) (early repair late directory : Bool)
    (state : Values) :
    overlapResult decoded early repair late directory = some state ↔
      decoded = some state ∧ early = true ∧ (repair = true → late = true) ∧
      directory = true := by
  cases early <;> cases repair <;> cases late <;> cases directory <;> simp [overlapResult]

theorem overlapSerial (decoded : Option Values) (repair late directory : Bool) :
    overlapResult decoded true repair late directory =
      (if (if repair then late else true) && directory then decoded else none) := by
  cases repair <;> simp [overlapResult]

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions.Overlay

/-- A bounded start and positive width yield precisely the intended
    inclusive interval, including the final legal start. -/
theorem scanBounds (n first width k : Nat) (positive : 0 < width)
    (fits : width ≤ n) (bound : first < n + 1 - width) :
    first + width - 1 < n ∧
    (first ≤ k ∧ k ≤ first + width - 1 ↔ first ≤ k ∧ k < first + width) := by
  omega

/-- Compare a materialized range against sequentially replayed edits
    at every requested key, including the all-pending case. -/
theorem scannedKeys (b ds : List Change) (hb : Sorted b) (hd : Sorted ds)
    (keys : List Nat) :
    keys.map (run (fun _ => none) (emit (merge b ds))) =
      keys.map (run (run (fun _ => none) b) ds) := by
  rw [(rangeMerge b ds hb hd).2]

end PersistCollections.BPlusTree.Cow.Sessions.Overlay

namespace PersistCollections.BPlusTree.Cow.Sessions.Overlay

/-- Pushing the remaining intersecting children in reverse order keeps
    their forward order ahead of all work from ancestor branches. -/
theorem siblingStack {α : Type} (first : α) (rest stack : List α) :
    first :: (stack ++ rest.reverse).reverse =
      (first :: rest) ++ stack.reverse := by simp

/-- The two partition boundaries of an ordered leaf delimit the same
    rows as the inclusive scan, without copying the outer pieces. -/
theorem cachedSlice (below inside above : List Change) (lo hi : Nat)
    (left : ∀ x ∈ below, x.1 < lo)
    (middle : ∀ x ∈ inside, lo ≤ x.1 ∧ x.1 ≤ hi)
    (right : ∀ x ∈ above, hi < x.1) :
    (below ++ inside ++ above).filter (fun x => decide (lo ≤ x.1 ∧ x.1 ≤ hi)) =
      inside := by
  let keep := fun x : Change => decide (lo ≤ x.1 ∧ x.1 ≤ hi)
  have l : below.filter keep = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    simp [keep, Nat.not_le.mpr (left x hx)]
  have r : above.filter keep = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    simp [keep, Nat.not_le.mpr (right x hx)]
  have m : inside.filter keep = inside := by
    apply List.filter_eq_self.mpr
    intro x hx
    exact decide_eq_true (middle x hx)
  change (below ++ inside ++ above).filter keep = _
  simp [List.filter_append, l, m, r]

end PersistCollections.BPlusTree.Cow.Sessions.Overlay

namespace PersistCollections.BPlusTree.Cow.Sessions

abbrev Marks := Nat → Option Address

def touch (slot : Address → Nat) (marks : Marks) (addr : Address) : Bool × Marks :=
  let seen := marks (slot addr) == some addr
  (seen, fun i => if i = slot addr then (if seen then none else some addr) else marks i)

theorem secondTouch (slot : Address → Nat) (marks : Marks) (addr : Address)
    (fresh : marks (slot addr) ≠ some addr) :
    let first := touch slot marks addr
    let second := touch slot first.2 addr
    first.1 = false ∧ second.1 = true ∧ second.2 (slot addr) = none := by
  simp [touch, fresh]

/-- The Boolean on an event selects filtered leaf admission. Hits and
    unfiltered probes preserve the marks even on hash collisions. -/
def filteredProbe (file : PageFile) (lim : Limit) (slot : Address → Nat)
    (state : Pool × Marks) (event : Access × Bool) : Pool × Marks :=
  let (p, marks) := state
  let (a, filtered) := event
  let decision := if filtered && !(p.any (fun f => f.addr == a.addr))
    then touch slot marks a.addr else (true, marks)
  (fetch file lim p {a with admit := a.admit && decision.1}, decision.2)

theorem filteredSound (file : PageFile) (lim : Limit) (slot : Address → Nat)
    (state : Pool × Marks) (valid : Good file lim state.1)
    (events : List (Access × Bool)) :
    Good file lim (events.foldl (filteredProbe file lim slot) state).1 := by
  induction events generalizing state with
  | nil => exact valid
  | cons e es ih =>
    apply ih
    exact fetch_good valid _

theorem filteredRead (file : PageFile) (lim : Limit) (slot : Address → Nat)
    (marks : Marks) (events : List (Access × Bool)) (addr : Address) :
    readAt file (events.foldl (filteredProbe file lim slot) ([], marks)).1 addr =
      file[addr]?.join := by
  exact hit_or_miss (filteredSound file lim slot ([], marks) (by simp [Good, used]) events) addr

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

/-- Leaves form the eviction prefix. When an incoming leaf fits beside
    the branches, the FIFO recursion never removes a branch. -/
theorem keepBranches (lim : Limit) (leaf : Frame) (leaves branches : Pool)
    (slots : branches.length < lim.pages)
    (space : used branches + leaf.charge ≤ lim.bytes) :
    ∃ rest : Pool, enqueue lim leaf (leaves ++ branches) =
      rest ++ branches ++ [leaf] := by
  induction leaves with
  | nil =>
    refine ⟨[], ?_⟩
    cases branches with
    | nil => rfl
    | cons b bs => rw [List.nil_append, enqueue]; simp only [slots, space, and_self, ite_true]
  | cons l ls ih =>
    rw [List.cons_append, enqueue]
    split
    · exact ⟨l :: ls, rfl⟩
    · exact ih

/-- Moving the newly admitted leaf in front of the protected suffix
    leaves the file interpretation and the combined budget intact. -/
theorem priorityGood {file : PageFile} {lim : Limit} (leaves branches : Pool)
    (leaf : Frame) (valid : Good file lim (leaves ++ branches))
    (source : file[leaf.addr]?.join = some leaf.page)
    (slots : branches.length < lim.pages)
    (space : used branches + leaf.charge ≤ lim.bytes) :
    ∃ rest : Pool, Good file lim (rest ++ [leaf] ++ branches) ∧
      enqueue lim leaf (leaves ++ branches) = rest ++ branches ++ [leaf] := by
  obtain ⟨rest, eq⟩ := keepBranches lim leaf leaves branches slots space
  have h := enqueue_good leaf source (by constructor <;> omega) _ valid
  rw [eq] at h
  refine ⟨rest, ?_, eq⟩
  obtain ⟨count, bytes, sound⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · simp at count ⊢
    omega
  · simp [used] at bytes ⊢
    omega
  · intro f mem
    apply sound
    simp at mem ⊢
    exact mem.imp id Or.symm

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions.Overlay

/-- Copying only a validated leaf's interval preserves the full owned
    decoder's result, including empty or out-of-page intervals. -/
theorem copyLeafRange {A B : Type} (rows : List A) (copy : A → B)
    (start stop : Nat) :
    ((rows.drop start).take (stop - start)).map copy =
      ((rows.map copy).drop start).take (stop - start) := by
  simp [List.map_take, List.map_drop]

/-- Concatenating selected intervals in traversal order preserves both
    key order and multiplicity across any number of visited leaves. -/
theorem copyLeafRanges {A B : Type} (pages : List (List A × Nat × Nat)) (copy : A → B) :
    pages.flatMap (fun p => ((p.1.drop p.2.1).take (p.2.2 - p.2.1)).map copy) =
      pages.flatMap (fun p => ((p.1.map copy).drop p.2.1).take (p.2.2 - p.2.1)) := by
  simp only [copyLeafRange]

end PersistCollections.BPlusTree.Cow.Sessions.Overlay

namespace PersistCollections.BPlusTree.Cow.Sessions.Overlay

/-- Flatten validated leaves in traversal order once. Restriction on that
    index preserves the original per-leaf order and multiplicities. -/
theorem mappedRange {A : Type} (pages : List (List A)) (keep : A → Bool) :
    pages.flatten.filter keep = pages.flatMap (fun page => page.filter keep) := by
  induction pages with
  | nil => rfl
  | cons p ps ih => simp only [List.flatten_cons, List.filter_append, List.flatMap_cons, ih]

theorem mappedPoint {A : Type} (pages : List (List A)) (matchesKey : A → Bool) :
    pages.flatten.find? matchesKey =
      pages.findSome? (fun page => page.find? matchesKey) := by
  induction pages with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.flatten_cons, List.find?_append, ih, List.findSome?_cons]
    cases p.find? matchesKey <;> rfl

theorem mappedBudget (count stride budget : Nat) (pos : 0 < stride) :
    count ≤ budget / stride ↔ count * stride ≤ budget :=
  Nat.le_div_iff_mul_le pos

end PersistCollections.BPlusTree.Cow.Sessions.Overlay

namespace PersistCollections.BPlusTree.Cow.Sessions.Overlay

/-- The selected lower fence is at or below lo. Strict global ordering
    excludes all rows in previous leaves. The first omitted fence above hi
    similarly excludes its entire suffix. -/
theorem sparseInterval {V : Type} (before selected after : List (Nat × V))
    (lo hi : Nat)
    (ordered : (before ++ selected ++ after).Pairwise (fun x y => x.1 < y.1))
    (lower : before = [] ∨ ∃ r ∈ selected, r.1 ≤ lo)
    (upper : ∀ x xs, after = x :: xs → hi < x.1) :
    let keep := fun x : Nat × V => decide (lo ≤ x.1 ∧ x.1 ≤ hi)
    (before ++ selected ++ after).filter keep = selected.filter keep := by
  intro keep
  obtain ⟨prefixOrd, tailOrd, _⟩ := List.pairwise_append.mp ordered
  have left : before.filter keep = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    rcases lower with h | ⟨r,hr,le⟩
    · simp [h] at hx
    · have lt := (List.pairwise_append.mp prefixOrd).2.2 x hx r hr
      simp [keep, Nat.not_le.mpr (Nat.lt_of_lt_of_le lt le)]
  have right : after.filter keep = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    have gt : hi < x.1 := by
      cases after with
      | nil => simp at hx
      | cons y ys =>
        have bound := upper y ys rfl
        rcases List.mem_cons.mp hx with rfl | h
        · exact bound
        · exact Nat.lt_trans bound ((List.pairwise_cons.mp tailOrd).1 x h)
    simp [keep, Nat.not_le.mpr gt]
  simp [List.filter_append,left,right]

end PersistCollections.BPlusTree.Cow.Sessions.Overlay

namespace PersistCollections.BPlusTree.Cow.Sessions

/-- Each batch of speculative accesses represents the pages the kernel
    actually fetches, including an empty batch when advice is ignored. -/
def advisedReads (file : PageFile) (lim : Limit) :
    Pool → List (List Access × Address) → List (Option DiskPage)
  | _, [] => []
  | pool, (speculative, addr) :: rest =>
      let next := speculative.foldl (fetch file lim) pool
      readAt file next addr :: advisedReads file lim next rest

theorem advisedReadsExact (file : PageFile) (lim : Limit) (pool : Pool)
    (valid : Good file lim pool) (trace : List (List Access × Address)) :
    advisedReads file lim pool trace = trace.map (fun pair => file[pair.2]?.join) := by
  induction trace generalizing pool with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨speculative, addr⟩ := pair
    have next : Good file lim (speculative.foldl (fetch file lim) pool) := by
      induction speculative generalizing pool with
      | nil => exact valid
      | cons a more step => exact step _ (fetch_good valid a)
    rw [advisedReads, hit_or_miss next, ih _ next]
    rfl

theorem adviceSwitch (file : PageFile) (lim : Limit) (a b : List (List Access × Address))
    (same : a.map Prod.snd = b.map Prod.snd) :
    advisedReads file lim [] a = advisedReads file lim [] b := by
  have valid : Good file lim [] := by simp [Good,used]
  rw [advisedReadsExact file lim [] valid, advisedReadsExact file lim [] valid]
  simpa [List.map_map, Function.comp_def] using
    congrArg (List.map (fun addr : Address => file[addr]?.join)) same

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

/-- Result and whether the query hint was attempted on normal return. -/
def phasedIndex {α : Type} (start : Except Nat Unit) (build : Except Nat α)
    (finish : Except Nat Unit) : Except Nat α × Bool :=
  match start with
  | .error e => (.error e, false)
  | .ok _ => (build.bind (fun x => finish.map (fun _ => x)), true)

theorem phaseFailure {α : Type} (e : Nat) (finish : Except Nat Unit)
    (build : Except Nat α) :
    phasedIndex (.error e) build finish = (.error e, false) ∧
    phasedIndex (.ok ()) (.error e : Except Nat α) finish = (.error e, true) ∧
    phasedIndex (.ok ()) build (.ok ()) = (build, true) := by
  cases build <;> exact ⟨rfl,rfl,rfl⟩

theorem phaseExact (file : PageFile) (lim : Limit) (a b : List (List Access × Address))
    (same : a.map Prod.snd = b.map Prod.snd) {α : Type}
    (validate : List (Option DiskPage) → Except Nat (Option α)) :
    phasedIndex (.ok ()) (validate (advisedReads file lim [] a)) (.ok ()) =
      (validate (advisedReads file lim [] b), true) := by
  rw [adviceSwitch file lim a b same]
  exact (phaseFailure 0 (.ok ()) _).2.2

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

/-- Bisection chunks and predicted prefixes may end at different rows.
    A reader over the flattened ordered rows sees the same sequence. -/
theorem packingReadEquivalence {α β : Type} (fits : List α → Bool)
    (chunks : List (List α)) (nonempty : ∀ c ∈ chunks, 0 < c.length)
    (predicted : List (List α)) (run : Hinted fits chunks.flatten predicted)
    (read : List α → β) :
    read (chunks.flatMap (fun c => packRows fits c.length c)).flatten =
    read predicted.flatten := by
  rw [(hintedExact run).1]
  apply congrArg read
  clear run
  induction chunks with
  | nil => rfl
  | cons c cs ih =>
    have head := (packExact fits c.length c (nonempty c (by simp)) (Nat.le_refl _)).1
    have rest := ih (fun l h => nonempty l (by simp [h]))
    simp only [List.flatMap_cons, List.flatten_append, List.flatten_cons, head, rest]

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

/-- After completing the length header, only the bytes actually read
    count. A short prefix is completed from the same pinned file. -/
def bufferedPayload (n first : Nat) (bytes : List UInt8) :=
  let used := min first n
  (bytes.take first).take n ++ (bytes.drop used).take (n - used)

theorem bufferedPayloadExact (payload tail : List UInt8) (first : Nat) :
    bufferedPayload payload.length first (payload ++ tail) = payload := by
  unfold bufferedPayload
  simp only [List.take_take, Nat.min_comm payload.length first]
  generalize h : min first payload.length = k
  have bound : k ≤ payload.length := h ▸ Nat.min_le_right _ _
  rw [List.take_append_of_le_length bound, List.drop_append_of_le_length bound]
  have size : payload.length - k = (payload.drop k).length := by simp
  rw [size, List.take_left, List.take_append_drop]

theorem alignedDecodeExact {α : Type} (decode : List UInt8 → α)
    (payload tail : List UInt8) (ordinary aligned : Nat) :
    decode (bufferedPayload payload.length aligned (payload ++ tail)) =
    decode (bufferedPayload payload.length ordinary (payload ++ tail)) := by
  rw [bufferedPayloadExact, bufferedPayloadExact]

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

/-- A successful pinned read after the header has been validated. -/
structure BatchRead where
  payload : List UInt8
  tail : List UInt8
  first : Nat
  warm : Bool
  pinned : Bool
  probe : Bool

def batchPayload (r : BatchRead) : List UInt8 :=
  if r.warm && r.pinned && r.probe then
    (r.payload ++ r.tail).take r.payload.length
  else bufferedPayload r.payload.length r.first (r.payload ++ r.tail)

theorem pairedReadsExact {α : Type} (decode : List UInt8 → α)
    (trace : List BatchRead) :
    trace.map (fun r => decode (batchPayload r)) =
    trace.map (fun r => decode r.payload) := by
  simp only [batchPayload, List.take_left, bufferedPayloadExact, ite_self]

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

/-- True denotes an available pair of unchanged counters. A failed or
    unavailable observation discards the previous run of quiet batches. -/
def heatTrace (required : Nat) : Nat → List (BatchRead × Bool) → List BatchRead
  | _, [] => []
  | quiet, (r, silent) :: rest =>
    { r with warm := decide (required ≤ quiet) } ::
      heatTrace required (if silent && r.pinned then quiet + 1 else 0) rest

theorem heatReadsExact {α : Type} (decode : List UInt8 → α)
    (required quiet : Nat) (events : List (BatchRead × Bool)) :
    (heatTrace required quiet events).map (fun r => decode (batchPayload r)) =
    events.map (fun e => decode e.1.payload) := by
  rw [pairedReadsExact]
  induction events generalizing quiet with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨r, s⟩ := e
    simp only [heatTrace, List.map_cons, ih]

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions

/-- On the same ordered leaf trace the initial read size can vary per
    record. Decoding and selecting rows preserves order and multiplicity. -/
theorem alignedRangeExact {α : Type} (decode : List UInt8 → List α)
    (keep : α → Bool) (trace : List BatchRead) (windowSize : BatchRead → Nat) :
    trace.flatMap (fun r => (decode (bufferedPayload r.payload.length (windowSize r)
      (r.payload ++ r.tail))).filter keep) =
    (trace.flatMap (fun r => decode r.payload)).filter keep := by
  induction trace with
  | nil => rfl
  | cons r rest ih =>
    simp only [List.flatMap_cons, bufferedPayloadExact, List.filter_append] at ih ⊢
    rw [ih]

def paddedLink (stop addr unit limit : Nat) : Prop :=
  addr = stop ∨ (addr ≤ limit ∧
    addr = stop + (if stop % unit = 0 then 0 else unit - stop % unit))

theorem paddedLinkBound (stop addr unit limit : Nat) (u : 0 < unit)
    (h : paddedLink stop addr unit limit) :
    stop ≤ addr ∧ addr - stop < unit ∧ (addr ≠ stop → addr ≤ limit) := by
  have rem := Nat.mod_lt stop u
  rcases h with rfl | ⟨bound, eq⟩
  · omega
  · split at eq <;> omega

theorem paddedScanExact {α : Type} (decode : List UInt8 → List α)
    (keep : α → Bool) (trace : List BatchRead) (refill : BatchRead → Bool)
    (window : Nat) :
    trace.flatMap (fun r => (decode (bufferedPayload r.payload.length
      (if refill r then window else r.first) (r.payload ++ r.tail))).filter keep) =
    (trace.flatMap (fun r => decode r.payload)).filter keep :=
  alignedRangeExact decode keep trace (fun r => if refill r then window else r.first)

/-- A parent-selected record inside a speculative prefix. The bytes before
    the payload may include previous records, padding and the header.
    If the valid prefix is short, retry the ordinary pinned read. -/
def initialWindow (file : List UInt8) (valid offset len : Nat) :=
  if offset + len ≤ valid then
    ((file.take valid).drop offset).take len
  else (file.drop offset).take len

theorem initialWindowExact (prior payload tail : List UInt8) (valid : Nat) :
    initialWindow (prior ++ (payload ++ tail)) valid prior.length payload.length =
      payload := by
  unfold initialWindow
  split
  · next h =>
    rw [List.drop_take, List.drop_left, List.take_take,
      Nat.min_eq_left (show payload.length ≤ valid - prior.length by omega), List.take_left]
  · rw [List.drop_left, List.take_left]

def plannedWindow (rows density unit budget : Nat) :=
  let leaves := if rows = 0 then 0 else 1 + (rows - 1 + (density - 1)) / density
  min leaves (budget / unit) * unit

theorem plannedWindowBound (rows density unit budget : Nat) :
    plannedWindow rows density unit budget ≤ budget := by
  unfold plannedWindow
  exact Nat.le_trans (Nat.mul_le_mul_right unit (Nat.min_le_right _ _))
    (Nat.div_mul_le_self budget unit)

theorem plannedWindowExact {α : Type} (decode : List UInt8 → List α)
    (keep : α → Bool) (trace : List BatchRead) (rows density unit budget : Nat) :
    trace.flatMap (fun r => (decode (bufferedPayload r.payload.length
      (plannedWindow rows density unit budget) (r.payload ++ r.tail))).filter keep) =
    (trace.flatMap (fun r => decode r.payload)).filter keep :=
  alignedRangeExact decode keep trace (fun _ => plannedWindow rows density unit budget)

/-- Delay crediting the last leaf until its successor arrives. The first
    leaf is already excluded when entering this loop. -/
def delayedCount (prev : Nat) : List Nat → Nat
  | [] => 0
  | n :: ns => prev + delayedCount n ns

def interiorRows : List Nat → Nat
  | _ :: second :: more => delayedCount second more
  | _ => 0

theorem interiorRowsExact (first last : Nat) (middle : List Nat) :
    interiorRows (first :: (middle ++ [last])) = middle.sum := by
  induction middle generalizing first with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => simp [interiorRows, delayedCount]
    | cons y ys =>
      specialize ih x
      simp only [List.cons_append, interiorRows] at ih
      simp only [List.cons_append, interiorRows, delayedCount, List.sum_cons]
      rw [ih, List.sum_cons]

theorem learnedWindowBound (first last rows unit budget : Nat) (middle : List Nat) :
    plannedWindow rows (interiorRows (first :: (middle ++ [last])) / middle.length)
      unit budget ≤ budget := by
  rw [interiorRowsExact]
  exact plannedWindowBound _ _ _ _

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection

-- Unit increments at one key, in owner order. The bound permits a fixed-width
-- implementation whose successor law only holds below its maximum value.
theorem incrementReplies (encode : Nat → String) (f : Option String → Unit → String × Nat)
    (limit : Nat) (step : ∀ n, n < limit → f (some (encode n)) () = (encode (n+1), n+1))
    (s : Values) (k base : Nat) (initial : s k = some (encode base))
    (batches : List (List (Nat × Unit))) (n : Nat)
    (trace : batches.flatten = List.replicate n (k, ())) (bound : base+n ≤ limit) :
    let out := publications f s batches
    current s out.1 k = some (encode (base+n)) ∧ out.2 = List.range' (base+1) n := by
  have serial (v : Values) (a m : Nat) (start : v k = some (encode a))
      (ok : a+m ≤ limit) :
      let result := updateSerial f v (List.replicate m (k, ()))
      result.1 k = some (encode (a+m)) ∧ result.2 = List.range' (a+1) m := by
    induction m generalizing v a with
    | zero => simp [updateSerial, start]
    | succ m ih =>
      have recStep := ih (put v (k, some (encode (a+1)))) (a+1) (by simp [put]) (by omega)
      rw [show a+1+m = a+m.succ by omega] at recStep
      simp only [List.replicate_succ, updateSerial, start, step a (by omega), List.range']
      exact ⟨recStep.1, congrArg (List.cons (a+1)) recStep.2⟩
  have eq := publicationSerial f s batches
  rw [trace] at eq
  have h := serial s base n initial bound
  rw [← eq] at h
  exact h

end PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection

namespace PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection

-- Successful full-budget sweeps, no further releases during this interval.
-- A lost signal costs at most the remaining countdown before draining starts.
theorem missedReleaseDebt (limit batch ticks remaining debt : Nat) :
    gatedDebt limit batch ticks remaining false debt =
      debt - (ticks - remaining) * batch := by
  induction remaining generalizing ticks with
  | zero => simpa using gateDrains limit batch ticks 0 debt false (Or.inr rfl)
  | succ r ih =>
    cases ticks with
    | zero => simp [gatedDebt]
    | succ t => simpa [gatedDebt, gateNext] using ih t

-- Each triple is (newly eligible files, ticks before the next release, signal).
-- At each boundary the countdown may be any legal value, including after a reset.
def releaseBounds (limit batch peak : Nat) :
    Nat → List (Nat × Nat × Bool) → Prop
  | d, [] => d = 0
  | d, (files,ticks,wake)::rest =>
    ∀ r ≤ limit, (∀ i, 0 < i → i ≤ ticks →
      gatedDebt limit batch i r wake (d+files) ≤ peak) ∧
      releaseBounds limit batch peak (gatedDebt limit batch ticks r wake (d+files)) rest

theorem jitterReleaseBound (limit batch peak : Nat) (events : List (Nat × Nat × Bool))
    (capacity : ∀ e ∈ events, e.1 ≤ (e.2.1 - (if e.2.2 then 0 else limit)) * batch)
    (burst : ∀ e ∈ events, e.1 ≤ peak + (if e.2.2 then batch else 0)) :
    releaseBounds limit batch peak 0 events := by
  induction events with
  | nil => rfl
  | cons event rest ih =>
    obtain ⟨files,ticks,wake⟩ := event
    have cap := capacity _ List.mem_cons_self
    have size := burst _ List.mem_cons_self
    have tail := ih (fun e h => capacity e (List.mem_cons_of_mem _ h))
      (fun e h => burst e (List.mem_cons_of_mem _ h))
    rw [releaseBounds]
    intro r hr
    cases wake <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at cap size
    · simp only [missedReleaseDebt, Nat.zero_add]
      have h := Nat.mul_le_mul_right batch (Nat.sub_le_sub_left hr ticks)
      rw [Nat.sub_eq_zero_of_le (Nat.le_trans cap h)]
      exact ⟨fun _ _ _ => by omega, tail⟩
    · simp only [gateDrains _ _ _ _ _ true (Or.inl rfl), Nat.zero_add]
      rw [Nat.sub_eq_zero_of_le cap]
      refine ⟨?_, tail⟩
      intro i hi _
      have h := Nat.mul_le_mul_right batch hi
      rw [Nat.one_mul] at h
      omega

end PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection

namespace PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection

-- Rust uses a checked subtraction and positive u64 inputs. The rounded
-- quotient is at most the burst, so the intermediate addition fits too.
def intervalSkips (batch burst ticks : Nat) : Option Nat :=
  let need := (burst-1) / batch + 1
  if need ≤ ticks then some (ticks-need) else none

theorem intervalFits (batch burst : Nat) (positive : 0 < burst) :
    (burst-1) / batch + 1 ≤ burst := by
  have := Nat.div_le_self (burst-1) batch
  omega

-- A successful plan is the greatest safe skip count. None means that even
-- sweeping on every tick cannot cover the maximum release in time.
theorem intervalOptimal (batch burst ticks skips : Nat)
    (b : 0 < batch) (d : 0 < burst) :
    (∃ limit, intervalSkips batch burst ticks = some limit ∧ skips ≤ limit) ↔
      burst ≤ (ticks-skips) * batch := by
  have eq := Nat.div_lt_iff_lt_mul (x := burst-1) (y := ticks-skips) b
  unfold intervalSkips
  dsimp
  generalize (burst-1) / batch = q at *
  split <;> simp <;> omega

theorem intervalSafe (batch burst ticks limit : Nat)
    (b : 0 < batch) (d : 0 < burst) (selected : intervalSkips batch burst ticks = some limit)
    (events : List (Nat × Nat × Bool))
    (bounds : ∀ e ∈ events, e.1 ≤ burst ∧ ticks ≤ e.2.1) :
    releaseBounds limit batch burst 0 events := by
  have safe := (intervalOptimal batch burst ticks limit b d).mp ⟨limit, selected, Nat.le_refl _⟩
  apply jitterReleaseBound
  · intro e he
    obtain ⟨files, gap⟩ := bounds e he
    apply Nat.le_trans (Nat.le_trans files safe)
    apply Nat.mul_le_mul_right
    split <;> omega
  · intro e he
    exact Nat.le_trans (bounds e he).1 (Nat.le_add_right _ _)

end PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection

namespace PersistCollections.BPlusTree.Cow.Sessions

-- The committed prefix is immutable for the lifetime of the session.
-- The decoder receives bytes at the original address and validates the same
-- absolute record bounds regardless of whether the suffix was retained.
def tailLookup {α : Type} (decode : Nat → List UInt8 → α)
    (committed : List UInt8) (budget address : Nat) : α :=
  let start := committed.length - budget
  if budget ≠ 0 ∧ start ≤ address then
    decode address ((committed.drop start).drop (address - start))
  else decode address (committed.drop address)

theorem tailLookupExact {α : Type} (decode : Nat → List UInt8 → α)
    (committed : List UInt8) (budget address : Nat) :
    tailLookup decode committed budget address = decode address (committed.drop address) := by
  unfold tailLookup
  dsimp
  split
  · next h => rw [List.drop_drop, Nat.add_sub_of_le h.2]
  · rfl

theorem retainedTailBound (committed : List UInt8) (budget : Nat) :
    (committed.drop (committed.length - budget)).length = min budget committed.length := by
  rw [List.length_drop]
  omega

end PersistCollections.BPlusTree.Cow.Sessions

namespace PersistCollections.BPlusTree.Cow.Sessions.PinnedResults

variable {K V : Type} [DecidableEq K]

/-- A rejected miss leaves existing entries untouched. Decisions may vary per request. -/
def admittedReads (load : K → Option V) (c : Entries K V) :
    List (Request K × (K → Option V → Bool)) → List (Option V)
  | [] => []
  | (r, accept) :: rs =>
    let v := probe load c r
    let next := if !r.bypass && (c r.key).isNone && !(accept r.key v)
                then c else update load c r
    v :: admittedReads load next rs

theorem admittedReadsExact (source load : K → Option V) (same : ∀ k, load k = source k)
    (c : Entries K V) (ok : exactFor source c)
    (rs : List (Request K × (K → Option V → Bool))) :
    admittedReads load c rs = rs.map (fun p => source p.1.key) := by
  induction rs generalizing c with
  | nil => rfl
  | cons p rs ih =>
    obtain ⟨r, accept⟩ := p
    rw [admittedReads, List.map_cons]
    rw [List.cons.injEq]
    constructor
    · exact probeExact source load same c ok r
    · apply ih
      split
      · exact ok
      · exact updateExact source load same c ok r

end PersistCollections.BPlusTree.Cow.Sessions.PinnedResults

namespace PersistCollections.BPlusTree.Cow.Sessions.PinnedResults

variable {K V S : Type} [DecidableEq K]

/-- The shadow observes a completed request. A switch discards local entries. -/
def adaptiveReads (load : K → Option V) (policy : S → K → S × Bool)
    (bypass : S → Bool) (s : S) (c : Entries K V) : List (K × (K → Bool)) → List (Option V)
  | [] => []
  | (k, keep) :: rest =>
    let r : Request K := ⟨k, bypass s, keep⟩
    let decision := policy s k
    probe load c r :: adaptiveReads load policy bypass decision.1
      (if decision.2 then fun _ => none else update load c r) rest

theorem adaptiveReadsExact (source load : K → Option V) (same : ∀ k, load k = source k)
    (policy : S → K → S × Bool) (bypass : S → Bool) (s : S)
    (c : Entries K V) (ok : exactFor source c) (rs : List (K × (K → Bool))) :
    adaptiveReads load policy bypass s c rs = rs.map (fun p => source p.1) := by
  induction rs generalizing s c with
  | nil => rfl
  | cons p rs ih =>
    obtain ⟨k, keep⟩ := p
    rw [adaptiveReads, List.map_cons, List.cons.injEq]
    constructor
    · exact probeExact source load same c ok ⟨k, bypass s, keep⟩
    · apply ih
      split
      · simp [exactFor]
      · exact updateExact source load same c ok _

end PersistCollections.BPlusTree.Cow.Sessions.PinnedResults

namespace PersistCollections.BPlusTree.Cow.Sessions.StreamLeaf

variable {V : Type}

/-- The decoder supplies key/value pairs. A missing outer option is corruption. -/
def scan (q : Nat) (valid : Nat → Bool) (hit : Option V) :
    List (Nat × V) → Option (Option V)
  | [] => some hit
  | (k,v) :: xs =>
    if valid k then scan q (fun j => decide (k < j)) (if k = q then some v else hit) xs
    else none

def ordered (valid : Nat → Bool) : List (Nat × V) → Bool
  | [] => true
  | (k,_) :: xs => valid k && ordered (fun j => decide (k < j)) xs

def lookup (q : Nat) : List (Nat × V) → Option V
  | [] => none
  | (k,v) :: xs => if k = q then some v else lookup q xs

theorem scanExact (q : Nat) (xs : List (Nat × V)) (valid : Nat → Bool)
    (hit : Option V) (past : hit ≠ none → ∀ j, valid j = true → q < j) :
    scan q valid hit xs =
      if ordered valid xs then some (hit.or (lookup q xs)) else none := by
  induction xs generalizing valid hit with
  | nil => cases hit <;> rfl
  | cons r xs ih =>
    obtain ⟨k,v⟩ := r
    by_cases h : valid k = true
    · have next : (if k = q then some v else hit) ≠ none →
          ∀ j, decide (k < j) = true → q < j := by
        intro ne j hj
        simp at hj
        split at ne
        · omega
        · have := past ne k h
          omega
      simp only [scan, h, ite_true, ordered, Bool.true_and, lookup]
      rw [ih _ _ next]
      by_cases eq : k = q
      · cases hit with
        | none => simp [eq]
        | some w => have := past (by simp) k h; omega
      · simp [eq]
    · simp [scan, ordered, h]

theorem leafExact (q first : Nat) (xs : List (Nat × V)) :
    scan q (fun k => decide (k = first)) none xs =
      if ordered (fun k => decide (k = first)) xs then some (lookup q xs) else none := by
  rw [scanExact _ _ _ _ (by simp)]
  rfl

/-- The frame layer checks count, successful complete decoding and no trailing data. -/
theorem checkedExact (q first limit : Nat) (xs : List (Nat × V)) (complete : Bool) :
    (if complete && decide (0 < xs.length ∧ xs.length ≤ limit)
     then scan q (fun k => decide (k = first)) none xs else none) =
    if complete && decide (0 < xs.length ∧ xs.length ≤ limit) &&
        ordered (fun k => decide (k = first)) xs then some (lookup q xs) else none := by
  rw [leafExact]
  generalize (complete && decide (0 < xs.length ∧ xs.length ≤ limit)) = valid
  cases valid <;> simp

end PersistCollections.BPlusTree.Cow.Sessions.StreamLeaf

namespace PersistCollections.BPlusTree.Batch

-- src/durable_bplus_tree/ranges.rs. Tags identify original input slots.
-- A group can bridge arbitrary gaps. Its bounding interval is read once.
abbrev Request := Nat × Interval

def hull (a b : Interval) : Interval :=
  ⟨min a.first b.first, max a.last b.last⟩

def bounds : List Request → Interval
  | [] => ⟨1, 0⟩
  | [r] => r.2
  | r :: s :: rs => hull r.2 (bounds (s :: rs))

theorem covers {r : Request} {group : List Request} (h : r ∈ group) :
    (bounds group).first ≤ r.2.first ∧ r.2.last ≤ (bounds group).last := by
  induction group with
  | nil => simp at h
  | cons a rest ih =>
    cases rest with
    | nil => simp at h; subst r; simp [bounds]
    | cons b tail =>
      simp only [bounds, hull]
      rcases List.mem_cons.mp h with eq | mem
      · subst r; omega
      · obtain ⟨_, _⟩ := ih mem
        omega

theorem project {depth : Nat} {root : Page} (valid : Valid depth root)
    {r : Request} {group : List Request} (h : r ∈ group) :
    rangeRows (visit (bounds group) depth root) r.2 = visit r.2 depth root := by
  rw [visit_eq_rangeRows _ _ _ valid, visit_eq_rangeRows _ _ _ valid]
  obtain ⟨_, _⟩ := covers h
  unfold rangeRows
  rw [List.filter_filter]
  congr 1
  funext row
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Interval.contains, decide_eq_true_eq]
  omega

def deliver (depth : Nat) (root : Page) (group : List Request) : List (Nat × List Row) :=
  let rows := visit (bounds group) depth root
  group.map fun r => (r.1, rangeRows rows r.2)

-- Every reordering and grouping preserving tagged requests delivers the
-- same per-slot ordered lists, including repeated and reversed intervals.
theorem schedule {depth : Nat} {root : Page} (valid : Valid depth root)
    (groups : List (List Request)) (requests : List Request)
    (partition : groups.flatten.Perm requests) :
    (groups.flatMap (deliver depth root)).Perm
      (requests.map fun r => (r.1, visit r.2 depth root)) := by
  have same : ∀ group, deliver depth root group =
      group.map (fun r => (r.1, visit r.2 depth root)) := by
    intro group
    apply List.map_congr_left
    intro r hr
    exact congrArg (Prod.mk r.1) (project valid hr)
  rw [show deliver depth root = _ from funext same]
  simpa only [List.map_flatten, List.flatMap_def, List.map_map, Function.comp_def] using
    partition.map (fun r => (r.1, visit r.2 depth root))

end PersistCollections.BPlusTree.Batch

namespace PersistCollections.BPlusTree.ScanMemo

-- Model of src/durable_bplus_tree/session/memo.rs. The input is the result
-- of rereading the current frame, not an address or generation token.
abbrev Frame := List UInt8

variable {α : Type} (decode : Frame → Option α)

structure Entry where
  bytes : Frame
  value : α
  admitted : decode bytes = some value

abbrev Cache := Nat → Option (Entry decode)

structure Probe (α : Type) where
  address : Nat
  current : Option Frame
  fence : α → Bool

def direct (p : Probe α) : Option α :=
  (p.current.bind decode).filter p.fence

def reuse (cache : Cache decode) (p : Probe α) : Option α :=
  (p.current.bind fun bytes =>
    match cache p.address with
    | none => decode bytes
    | some e => if bytes = e.bytes then some e.value else decode bytes).filter p.fence

theorem reuse_eq (cache : Cache decode) (p : Probe α) :
    reuse decode cache p = direct decode p := by
  unfold reuse direct
  cases p.current with
  | none => rfl
  | some bytes =>
    cases cache p.address with
    | none => rfl
    | some e =>
      by_cases h : bytes = e.bytes
      · simp [h, e.admitted]
      · simp [h]

-- Eviction, replacement and snapshot changes are unrestricted between probes.
-- An entry carries the successful decode that justifies retaining its value.
def observe (step : Cache decode → Probe α → Option α → Cache decode) :
    Cache decode → List (Probe α) → List (Option α)
  | _, [] => []
  | cache, p :: ps =>
    let result := reuse decode cache p
    result :: observe step (step cache p result) ps

theorem observe_eq (step : Cache decode → Probe α → Option α → Cache decode)
    (cache : Cache decode) (ps : List (Probe α)) :
    observe decode step cache ps = ps.map (direct decode) := by
  induction ps generalizing cache with
  | nil => rfl
  | cons p ps ih => simp only [observe, List.map_cons, reuse_eq, ih]

end PersistCollections.BPlusTree.ScanMemo

namespace PersistCollections.BPlusTree.Cow.Sessions.Capacity

-- A charge belongs to an admission, not an address. Different decodings
-- of the same page may retain vectors with different capacities.
abbrev Entries := List (Frame × Nat)

structure Policy where
  encoded : Limit
  resident : Option Nat

def Fits (b : Policy) (xs : Entries) : Prop :=
  (xs.map Prod.fst).length ≤ b.encoded.pages ∧
  used (xs.map Prod.fst) ≤ b.encoded.bytes ∧
  (xs.map Prod.snd).sum ≤ b.resident.getD (xs.map Prod.snd).sum

def Valid (file : PageFile) (b : Policy) (xs : Entries) : Prop :=
  Good file b.encoded (xs.map Prod.fst) ∧ Fits b xs

structure Step where
  policy : Policy
  -- Any eviction order, including dropping everything on migration.
  keep : Frame × Nat → Bool
  request : Access
  measured : Option Nat

def incoming (file : PageFile) (s : Step) : Entries :=
  match file[s.request.addr]?.join, s.measured, s.policy.resident with
  | some page, size, cap =>
    if s.request.admit && (cap.isNone || size.isSome) then
      [(⟨s.request.addr, page, s.request.charge⟩, size.getD 0)]
    else []
  | _, _, _ => []

def advancePool (file : PageFile) (xs : Entries) (s : Step) : Entries :=
  let trial := xs.filter s.keep ++ incoming file s
  if trial.length ≤ s.policy.encoded.pages ∧
      used (trial.map Prod.fst) ≤ s.policy.encoded.bytes ∧
      (trial.map Prod.snd).sum ≤ s.policy.resident.getD (trial.map Prod.snd).sum
  then trial else []

theorem preserve {file : PageFile} {b : Policy} {xs : Entries}
    (ok : Valid file b xs) (s : Step) : Valid file s.policy (advancePool file xs s) := by
  unfold advancePool
  dsimp only
  split
  · rename_i fit
    refine ⟨⟨by simpa using fit.1, fit.2.1, ?_⟩, by simpa [Fits] using fit⟩
    intro f hf
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf
    rcases List.mem_append.mp hx with old | fresh
    · exact ok.1.2.2 _ (List.mem_map.mpr ⟨x, (List.mem_filter.mp old).1, rfl⟩)
    · unfold incoming at fresh
      split at fresh
      · rename_i page hp
        split at fresh
        · simp at fresh
          subst x
          exact hp
        · simp at fresh
      · simp at fresh
  · simp [Valid, Good, Fits, used]

def run (file : PageFile) (xs : Entries) : List Step → List (Option DiskPage)
  | [] => []
  | s :: ss => readAt file (xs.map Prod.fst) s.request.addr ::
      run file (advancePool file xs s) ss

theorem run_exact (file : PageFile) (steps : List Step) {xs : Entries} {b : Policy}
    (ok : Valid file b xs) :
    run file xs steps = steps.map (fun s => file[s.request.addr]?.join) := by
  induction steps generalizing xs b with
  | nil => rfl
  | cons s ss ih =>
    rw [run, hit_or_miss ok.1, ih (preserve ok s)]
    rfl

theorem query_exact {α : Type} (file : PageFile) (steps : List Step)
    (finish : List (Option DiskPage) → α) :
    finish (run file [] steps) = finish (steps.map (fun s => file[s.request.addr]?.join)) := by
  exact congrArg finish (run_exact file steps (b := ⟨⟨0,0⟩, none⟩)
    (by simp [Valid, Good, Fits, used]))

end PersistCollections.BPlusTree.Cow.Sessions.Capacity

namespace PersistCollections.BPlusTree.BorrowedDescent

-- The suffix starts at child_index (seek_eq_partition). Only the first
-- separator and its immediate successor are needed for the fast path.
def single (q : Interval) : List Child → Option Child
  | [] => none
  | [a] => if a.1 ≤ q.last then some a else none
  | a :: b :: _ => if a.1 ≤ q.last ∧ q.last < b.1 then some a else none

theorem one (q : Interval) (xs : List Child) (c : Child)
    (h : single q xs = some c) :
    xs.takeWhile (fun a => decide (a.1 ≤ q.last)) = [c] := by
  cases xs with
  | nil => simp [single] at h
  | cons a rest =>
    cases rest with
    | nil =>
      by_cases le : a.1 ≤ q.last <;> simp [single, le] at h
      simp [List.takeWhile, le, ← h]
    | cons b tail =>
      by_cases ok : a.1 ≤ q.last ∧ q.last < b.1
      · simp [single, ok] at h
        simp [List.takeWhile, ok.1, Nat.not_le.mpr ok.2, ← h]
      · simp [single, ok] at h

-- Copy only the prefix through the upper fence. Its length models the
-- partition point on a suffix of sorted separators.
def copied (q : Interval) (xs : List Child) : List Child :=
  xs.take (xs.takeWhile (fun a => decide (a.1 ≤ q.last))).length

theorem copied_exact (q : Interval) (xs : List Child) :
    copied q xs = xs.takeWhile (fun a => decide (a.1 ≤ q.last)) := by
  unfold copied
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    by_cases le : a.1 ≤ q.last <;> simp [List.takeWhile, le, ih]

-- Hits can vary at every level. Wider hits own just the selected window.
def walk (hit : Nat → Bool) (q : Interval) : Nat → Page → List Row
  | d + 1, .branch cs =>
    let sub := fun c : Child => walk hit q d c.2
    match hit d, single q (seek q.first cs) with
    | true, some c => sub c
    | true, none => (copied q (seek q.first cs)).flatMap sub
    | false, _ => (window q cs).flatMap sub
  | d, page => visit q d page

theorem same (hit : Nat → Bool) (q : Interval) (d : Nat) (page : Page) :
    walk hit q d page = visit q d page := by
  induction d generalizing page with
  | zero => rfl
  | succ d ih =>
    cases page with
    | leaf => rfl
    | branch cs =>
      rw [walk, visit]
      dsimp only
      split
      · rename_i c _ h
        rw [window, one q _ c h]
        simp [ih]
      · simp only [ih, copied_exact, window]
      · simp only [ih]

theorem exactRange (hit : Nat → Bool) (q : Interval) (d : Nat) (page : Page)
    (valid : Valid d page) :
    walk hit q d page = rangeRows (flatten d page) q := by
  rw [same, visit_eq_rangeRows q d page valid]

end PersistCollections.BPlusTree.BorrowedDescent

namespace PersistCollections.BPlusTree.Cow.Sessions.LeafReuse

-- Stack top at the right. A child is owned until popped, even if admitting
-- its parent or another child evicts a cached page.
abbrev Task := Nat × Page

def pending (q : Interval) (stack : List Task) : List Row :=
  stack.reverse.flatMap (fun t => visit q t.1 t.2)

def push (q : Interval) (d : Nat) (cs : List Child) (rest : List Task) :=
  rest ++ ((window q cs).map (fun c => (d, c.2))).reverse

theorem push_exact (q : Interval) (d : Nat) (cs : List Child) (rest : List Task) :
    pending q (push q d cs rest) =
      pending q (rest ++ [(d + 1, .branch cs)]) := by
  simp [pending, push, visit, List.flatMap_def, Function.comp_def]

-- A borrowed interior leaf needs no slicing. At the edges take only the
-- contiguous rows between the two partition points of the ordered leaf.
def covered (q : Interval) (rows : List Row) : Bool :=
  match rows.head?, rows.getLast? with
  | some a, some b => decide (q.first ≤ a.id ∧ b.id ≤ q.last)
  | _, _ => false

theorem endpoints (q : Interval) (rows : List Row) (ok : orderedRows rows)
    (full : covered q rows) : ∀ r ∈ rows, q.contains r.id := by
  unfold covered at full
  split at full
  · rename_i a b ha hb
    have bounds := of_decide_eq_true full
    intro r hr
    have lo : a.id ≤ r.id := by
      obtain ⟨ys, eq⟩ := List.head?_eq_some_iff.mp ha
      rw [eq] at hr ok
      rcases List.mem_cons.mp hr with h | h
      · exact Nat.le_of_eq (congrArg Row.id h.symm)
      · exact Nat.le_of_lt ((List.pairwise_cons.mp ok).1 r h)
    have hi : r.id ≤ b.id := by
      obtain ⟨ys, eq⟩ := List.getLast?_eq_some_iff.mp hb
      rw [eq] at hr ok
      rcases List.mem_append.mp hr with h | h
      · exact Nat.le_of_lt ((List.pairwise_append.mp ok).2.2 r h b (by simp))
      · simp at h
        exact Nat.le_of_eq (congrArg Row.id h)
    exact decide_eq_true ⟨Nat.le_trans bounds.1 lo, Nat.le_trans hi bounds.2⟩
  · contradiction

def slice (q : Interval) (rows : List Row) :=
  if covered q rows then rows
  else (rows.dropWhile (fun r => decide (r.id < q.first))).takeWhile
    (fun r => decide (r.id ≤ q.last))

theorem slice_exact (q : Interval) (rows : List Row) (d : Nat) (ok : orderedRows rows) :
    slice q rows = visit q (d+1) (.leaf rows) := by
  unfold slice
  split
  · rename_i all
    rw [visit_eq_rangeRows q (d+1) (.leaf rows) ok, flatten]
    exact (List.filter_eq_self.mpr (endpoints q rows ok all)).symm
  · rfl

-- Completed walks only. A failed read or callback can expose a prefix.
inductive Finish (q : Interval) : List Task → List Row → Prop where
  | empty : Finish q [] []
  | branch (rest : List Task) (d : Nat) (cs : List Child) (out : List Row) :
      Finish q (push q d cs rest) out →
      Finish q (rest ++ [(d + 1, .branch cs)]) out
  | leaf (rest : List Task) (d : Nat) (rows out : List Row) :
      orderedRows rows → Finish q rest out →
      Finish q (rest ++ [(d + 1, .leaf rows)]) (slice q rows ++ out)

theorem finish_exact {q : Interval} {stack : List Task} {out : List Row}
    (done : Finish q stack out) : out = pending q stack := by
  induction done with
  | empty => rfl
  | branch rest d cs out _ ih => exact ih.trans (push_exact q d cs rest)
  | leaf rest d rows out ok _ ih =>
    rw [slice_exact q rows d ok, ih]
    simp [pending]

-- Resolve the observed page trace against one fixed version. The resolver
-- (physical decoding and tree assembly) is shared with the uncached scan.
theorem cached_range (file : PageFile) (steps : List Capacity.Step)
    (resolve : List (Option DiskPage) → Page) (q : Interval) (d : Nat)
    (root : Page) (out : List Row)
    (pinned : resolve (steps.map (fun s => file[s.request.addr]?.join)) = root)
    (valid : Valid d root)
    (done : Finish q [(d, resolve (Capacity.run file [] steps))] out) :
    out = rangeRows (flatten d root) q := by
  rw [Capacity.query_exact file steps resolve, pinned] at done
  rw [finish_exact done, ← visit_eq_rangeRows q d root valid]
  simp [pending]

end PersistCollections.BPlusTree.Cow.Sessions.LeafReuse

namespace PersistCollections.BPlusTree.Cow.Sessions.AdaptiveRanges

-- Estimates and controller state may choose a different path for every
-- request. Only the pinned version is shared across the entire trace.
inductive Strategy where
  | buffered
  | branches
  | leaves

inductive Executes (root : Page) (d : Nat) (q : Interval) :
    Strategy → List Row → Prop where
  | buffered : Executes root d q .buffered (visit q d root)
  | branches (hit : Nat → Bool) :
      Executes root d q .branches (BorrowedDescent.walk hit q d root)
  | leaves (file : PageFile) (steps : List Capacity.Step)
      (resolve : List (Option DiskPage) → Page) (out : List Row)
      (pinned : resolve (steps.map (fun s => file[s.request.addr]?.join)) = root)
      (done : LeafReuse.Finish q [(d, resolve (Capacity.run file [] steps))] out) :
      Executes root d q .leaves out

theorem exact_scan {root : Page} {d : Nat} {q : Interval} {s : Strategy}
    {out : List Row} (valid : Valid d root) (execution : Executes root d q s out) :
    out = rangeRows (flatten d root) q := by
  cases execution with
  | buffered => exact visit_eq_rangeRows q d root valid
  | branches hit => exact BorrowedDescent.exactRange hit q d root valid
  | leaves file steps resolve rows pinned done =>
    exact LeafReuse.cached_range file steps resolve q d root _ pinned valid done

-- List order and multiplicity are observable, including repeated intervals.
inductive Runs (root : Page) (d : Nat) :
    List Strategy → List Interval → List (List Row) → Prop where
  | nil : Runs root d [] [] []
  | cons {s q out ss qs results} :
      Executes root d q s out → Runs root d ss qs results →
      Runs root d (s :: ss) (q :: qs) (out :: results)

theorem trace_exact {root : Page} {d : Nat} {ss : List Strategy}
    {qs : List Interval} {results : List (List Row)} (valid : Valid d root)
    (h : Runs root d ss qs results) :
    results = qs.map (rangeRows (flatten d root)) := by
  induction h with
  | nil => rfl
  | cons execution _ ih => rw [List.map_cons, exact_scan valid execution, ih]

theorem strategies_agree {root : Page} {d : Nat} {a b : List Strategy}
    {qs : List Interval} {xs ys : List (List Row)} (valid : Valid d root)
    (left : Runs root d a qs xs) (right : Runs root d b qs ys) : xs = ys :=
  (trace_exact valid left).trans (trace_exact valid right).symm

end PersistCollections.BPlusTree.Cow.Sessions.AdaptiveRanges

namespace PersistCollections.BPlusTree.Cow.Sessions.AdaptiveRanges

-- A prediction can be arbitrarily wrong. The controller may even use
-- past output rows when learning from timings and occupancy.
structure Measurement where
  nanos : Nat
  misses : Nat
  hits : Nat
  resident : Nat

def coldSample (prior : Nat) (m : Measurement) : Nat :=
  if m.misses = 0 then prior else m.nanos * (m.misses + m.hits) / m.misses

theorem warm_preserves_sample (prior : Nat) (m : Measurement) (warm : m.misses = 0) :
    coldSample prior m = prior := by simp [coldSample, warm]

structure Feedback (S : Type) where
  choose : S → Interval → Strategy
  learn : S → Interval → List Row → Measurement → S

inductive Calibrated {S : Type} (model : Feedback S) (root : Page) (d : Nat) :
    S → List Interval → List (List Row) → Prop where
  | nil (state : S) : Calibrated model root d state [] []
  | next {state q rows qs results} (m : Measurement) :
      Executes root d q (model.choose state q) rows →
      Calibrated model root d (model.learn state q rows m) qs results →
      Calibrated model root d state (q :: qs) (rows :: results)

theorem erase_feedback {S : Type} {model : Feedback S} {root : Page} {d : Nat}
    {state : S} {qs : List Interval} {xs : List (List Row)}
    (h : Calibrated model root d state qs xs) :
    ∃ paths, Runs root d paths qs xs := by
  induction h with
  | nil => exact ⟨[], .nil⟩
  | next _ step _ ih =>
    obtain ⟨paths, run⟩ := ih
    exact ⟨_ :: paths, .cons step run⟩

theorem arbitrary_predictions_agree {S T : Type} {a : Feedback S} {b : Feedback T}
    {root : Page} {d : Nat} {s : S} {t : T} {qs : List Interval}
    {xs ys : List (List Row)} (valid : Valid d root)
    (left : Calibrated a root d s qs xs) (right : Calibrated b root d t qs ys) :
    xs = ys := by
  obtain ⟨_, l⟩ := erase_feedback left
  obtain ⟨_, r⟩ := erase_feedback right
  exact strategies_agree valid l r

end PersistCollections.BPlusTree.Cow.Sessions.AdaptiveRanges

namespace PersistCollections.BPlusTree.Cow.Sessions.AdaptiveRanges

-- Use the capacity estimate until the first comparable measurement.
-- Rust rounds the correction toward the new sample.
def correctRate (prior observed divisor : Nat) : Nat :=
  if prior ≤ observed then prior + (observed - prior + divisor - 1) / divisor
  else prior - (prior - observed + divisor - 1) / divisor

theorem correctRate_bounded {p h d limit : Nat} (hp : p ≤ limit)
    (hh : h ≤ limit) (hd : 0 < d) : correctRate p h d ≤ limit := by
  unfold correctRate
  split
  · have step : (h - p + d - 1) / d ≤ h - p := by
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul hd).mpr
      have lower := Nat.mul_le_mul_left (h - p) hd
      rw [Nat.succ_mul]
      omega
    omega
  · exact Nat.le_trans (Nat.sub_le _ _) hp

def capacityFeedback (choose : Nat → Interval → Strategy) (d : Nat) : Feedback Nat where
  choose := choose
  learn p _ _ m :=
    if m.hits + m.misses = 0 then p
    else correctRate p (m.hits * 1000000 / (m.hits + m.misses)) d

theorem capacity_predictions_agree {root : Page} {depth : Nat} {qs : List Interval}
    {xs ys : List (List Row)} {p q d e : Nat} {a b : Nat → Interval → Strategy}
    (valid : Valid depth root)
    (left : Calibrated (capacityFeedback a d) root depth p qs xs)
    (right : Calibrated (capacityFeedback b e) root depth q qs ys) :
    xs = ys := arbitrary_predictions_agree valid left right

end PersistCollections.BPlusTree.Cow.Sessions.AdaptiveRanges

namespace PersistCollections.BPlusTree.Cow.Sessions.AdaptiveRanges

-- One pool outlives the requests and the changes of path between them.
-- Before a request any part of it may be given back. The page accesses of
-- the request then admit and evict, each under the policy of its own step.
def settle (file : PageFile) (pool : Capacity.Entries) (steps : List Capacity.Step) :
    Capacity.Entries :=
  steps.foldl (Capacity.advancePool file) pool

theorem settle_valid {file : PageFile} (steps : List Capacity.Step) {b : Capacity.Policy}
    {pool : Capacity.Entries} (ok : Capacity.Valid file b pool) :
    ∃ after, Capacity.Valid file after (settle file pool steps) := by
  induction steps generalizing b pool with
  | nil => exact ⟨b, ok⟩
  | cons s ss ih => exact ih (Capacity.preserve ok s)

theorem kept_charge (keep : Frame × Nat → Bool) (g : Frame × Nat → Nat)
    (pool : Capacity.Entries) :
    ((pool.filter keep).map g).sum ≤ (pool.map g).sum := by
  induction pool with
  | nil => simp
  | cons x xs ih =>
    rw [List.filter_cons]
    split <;> simp only [List.map_cons, List.sum_cons] <;> omega

-- Giving pages back passes no limit: not the page count, not the encoded
-- bytes and not the budget of decoded bytes.
theorem release_valid {file : PageFile} {b : Capacity.Policy} {pool : Capacity.Entries}
    (ok : Capacity.Valid file b pool) (keep : Frame × Nat → Bool) :
    Capacity.Valid file b (pool.filter keep) := by
  obtain ⟨⟨pages, bytes, stored⟩, _, _, resident⟩ := ok
  have count : ((pool.filter keep).map Prod.fst).length ≤ b.encoded.pages := by
    have shorter := List.length_filter_le keep pool
    simp only [List.length_map] at pages ⊢
    omega
  have size : used ((pool.filter keep).map Prod.fst) ≤ b.encoded.bytes := by
    have smaller := kept_charge keep (fun x => x.1.charge) pool
    simp only [used, List.map_map] at bytes ⊢
    exact Nat.le_trans smaller bytes
  refine ⟨⟨count, size, ?_⟩, count, size, ?_⟩
  · intro f hf
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf
    exact stored _ (List.mem_map.mpr ⟨x, (List.mem_filter.mp hx).1, rfl⟩)
  · cases limit : b.resident with
    | none => simp
    | some cap =>
      rw [limit] at resident
      have smaller := kept_charge keep Prod.snd pool
      simp only [Option.getD_some] at resident ⊢
      omega

-- The path may change at every request while the pool stays. A buffered
-- scan leaves it alone, a branch descent and a leaf scan read through it.
inductive Serves (file : PageFile) (root : Page) (d : Nat) :
    Capacity.Entries → List Interval → List (List Row) → Prop where
  | done (pool : Capacity.Entries) : Serves file root d pool [] []
  | buffered {pool q qs results} (keep : Frame × Nat → Bool) :
      Serves file root d (pool.filter keep) qs results →
      Serves file root d pool (q :: qs) (visit q d root :: results)
  | branches {pool q qs results} (keep : Frame × Nat → Bool) (hit : Nat → Bool)
      (steps : List Capacity.Step) :
      Serves file root d (settle file (pool.filter keep) steps) qs results →
      Serves file root d pool (q :: qs) (BorrowedDescent.walk hit q d root :: results)
  | leaves {pool q out qs results} (keep : Frame × Nat → Bool)
      (steps : List Capacity.Step) (resolve : List (Option DiskPage) → Page)
      (pinned : resolve (steps.map (fun s => file[s.request.addr]?.join)) = root)
      (finished : LeafReuse.Finish q
        [(d, resolve (Capacity.run file (pool.filter keep) steps))] out) :
      Serves file root d (settle file (pool.filter keep) steps) qs results →
      Serves file root d pool (q :: qs) (out :: results)

-- What the pool held when a request began does not reach its rows: the
-- trace is one of the traces that start every leaf scan from an empty pool.
theorem forget_pool {file : PageFile} {root : Page} {d : Nat} {b : Capacity.Policy}
    {pool : Capacity.Entries} {qs : List Interval} {xs : List (List Row)}
    (ok : Capacity.Valid file b pool) (h : Serves file root d pool qs xs) :
    ∃ paths, Runs root d paths qs xs := by
  induction h generalizing b with
  | done => exact ⟨[], .nil⟩
  | buffered keep _ ih =>
    obtain ⟨paths, run⟩ := ih (release_valid ok keep)
    exact ⟨.buffered :: paths, .cons .buffered run⟩
  | branches keep hit steps _ ih =>
    obtain ⟨after, valid⟩ := settle_valid steps (release_valid ok keep)
    obtain ⟨paths, run⟩ := ih valid
    exact ⟨.branches :: paths, .cons (.branches hit) run⟩
  | leaves keep steps resolve pinned finished _ ih =>
    obtain ⟨after, valid⟩ := settle_valid steps (release_valid ok keep)
    obtain ⟨paths, run⟩ := ih valid
    rw [Capacity.run_exact file steps (release_valid ok keep),
      ← Capacity.run_exact file steps (xs := []) (b := ⟨⟨0, 0⟩, none⟩)
        (by simp [Capacity.Valid, Good, Capacity.Fits, used])] at finished
    exact ⟨.leaves :: paths, .cons (.leaves file steps resolve _ pinned finished) run⟩

theorem retained_exact {file : PageFile} {root : Page} {d : Nat} {b : Capacity.Policy}
    {pool : Capacity.Entries} {qs : List Interval} {xs : List (List Row)}
    (valid : Valid d root) (ok : Capacity.Valid file b pool)
    (h : Serves file root d pool qs xs) :
    xs = qs.map (rangeRows (flatten d root)) := by
  obtain ⟨_, run⟩ := forget_pool ok h
  exact trace_exact valid run

-- Keeping, narrowing or emptying the pool, in any order and after any
-- choice of paths, leaves every result list as it is.
theorem retention_agrees {file : PageFile} {root : Page} {d : Nat}
    {a b : Capacity.Policy} {kept emptied : Capacity.Entries} {qs : List Interval}
    {xs ys : List (List Row)} (valid : Valid d root)
    (left : Capacity.Valid file a kept) (right : Capacity.Valid file b emptied)
    (one : Serves file root d kept qs xs) (other : Serves file root d emptied qs ys) :
    xs = ys :=
  (retained_exact valid left one).trans (retained_exact valid right other).symm

end PersistCollections.BPlusTree.Cow.Sessions.AdaptiveRanges
