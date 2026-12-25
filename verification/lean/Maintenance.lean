import Generated.Funs
import ByteMaintenance

namespace PersistCollectionsProofKernel.Maintenance

open Aeneas Aeneas.Std Result
open PersistCollections PersistCollections.BPlusTree PersistCollections.BPlusTree.Cow
open PersistCollections.BPlusTree.Cow.Physical

abbrev Word := Std.U64
abbrev Pair := Word × Word

def natural (p : Pair) : Nat × Nat := (p.1.val, p.2.val)

/-- Keep extraction failures distinct from a normal Rust None. -/
def observe (r : Result (Option Pair)) : Result (Option (Nat × Nat)) := do
  let x ← r
  ok (x.map natural)

@[simp] theorem observe_ok (x : Option Pair) : observe (ok x) = ok (x.map natural) := by simp [observe]

theorem reclaim_exact (a b count : Word) :
    observe (reclaim_gap a b count) =
      ok (if a.val < b.val ∧ count.val < 4096 then some (a.val,b.val) else none) := by
  unfold reclaim_gap
  change observe (if a.val < b.val then
    if count.val < 4096 then ok (some (a,b)) else ok none else ok none) = _
  split <;> simp_all
  split <;> simp_all [natural]

def fit (lo size : Nat) (g : Nat × Nat) : Option (Nat × Nat) :=
  if lo ≤ g.1 ∧ g.1 + size ≤ g.2 then some (g.1, g.1 + size) else none

/-- Includes the checked-add overflow case. No wraparound assumption. -/
theorem reuse_exact (a b lo size : Word) :
    observe (reuse_gap a b lo size) = ok (fit lo.val size.val (a.val,b.val)) := by
  have bound := U64.le_max b
  have spec := U64.checked_add_bv_spec a size
  unfold reuse_gap
  split
  next h =>
    change a.val < lo.val at h
    simp [fit, Nat.not_le.mpr h]
  next h =>
    change ¬ a.val < lo.val at h
    have lower := Nat.le_of_not_gt h
    cases eq : U64.checked_add a size with
    | none =>
      rw [eq] at spec
      rw [U64.max_eq] at spec
      change 18446744073709551615 < a.val + size.val at spec
      have large : ¬ a.val + size.val ≤ b.val := by omega
      simp [lift, fit, large]
    | some n =>
      rw [eq] at spec
      have ne : n.val = a.val + size.val := spec.2.1
      simp only [lift, bind_ok]
      change observe (if n.val ≤ b.val then ok (some (a,n)) else ok none) = _
      split <;> simp_all [natural, fit]

/-- Semantics of iterating the extracted closure with Rust find_map. -/
def firstFit (lo size : Word) : List Pair → Result (Option (Nat × Nat))
  | [] => ok none
  | g :: gs => do
    let answer ← observe (reuse_gap g.1 g.2 lo size)
    match answer with
    | none => firstFit lo size gs
    | some p => ok (some p)

theorem first_fit_exact (lo size : Word) (gs : List Pair) :
    firstFit lo size gs = ok ((gs.map natural).findSome? (fit lo.val size.val)) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [firstFit, reuse_exact, List.map_cons, List.findSome?_cons]
    rw [show natural g = (g.1.val,g.2.val) from rfl]
    cases fit lo.val size.val (g.1.val,g.2.val) <;> simp [ih]

theorem target_exact (active : Bool) : compact_target active = ok (!active) := by
  cases active <;> rfl

theorem relocation_exact (key limit : Word) (mapped : Option Word) :
    observe (relocate_link key mapped limit) =
      ok (mapped.bind fun addr =>
        if addr.val < limit.val then some (key.val, addr.val) else none) := by
  cases mapped with
  | none => simp [relocate_link]
  | some addr =>
    change observe (if addr.val < limit.val then ok (some (key,addr)) else ok none) =
      ok (if addr.val < limit.val then some (key.val,addr.val) else none)
    split <;> simp [natural]

/-- The caller supplies consecutive (previous end, next start) pairs,
    including the sentinel at EOF. Adjacent frames give an empty interval. -/
def scan : List Pair → Nat → Result (List (Nat × Nat))
  | [], _ => ok []
  | g :: gs, remaining => do
    let count := U64.ofNatCore (4096 - remaining) (by
      change 4096 - remaining < 18446744073709551616
      omega)
    let gap ← observe (reclaim_gap g.1 g.2 count)
    match gap with
    | none => scan gs remaining
    | some p => do
      let tail ← scan gs (remaining - 1)
      ok (p :: tail)

theorem scan_exact (gs : List Pair) (remaining : Nat) (bound : remaining ≤ 4096) :
    scan gs remaining =
      ok (((gs.map natural).filter (fun g => decide (g.1 < g.2))).take remaining) := by
  induction gs generalizing remaining with
  | nil => simp [scan]
  | cons g gs ih =>
    rw [scan, reclaim_exact]
    have count : ∀ h, (U64.ofNatCore (4096 - remaining) h).val = 4096 - remaining :=
      fun _ => rfl
    rw [count, List.map_cons, List.filter_cons]
    cases remaining with
    | zero => simp [ih 0 (by decide)]
    | succ n =>
      have h : 4095 - n < 4096 := by omega
      by_cases lt : g.1.val < g.2.val
      · simp [natural, lt, h, ih n (by omega)]
      · simp [natural, lt, ih (n+1) bound]

/-- A first-fit success lies entirely in one admitted interval. -/
theorem found_inside (gs : List (Nat × Nat)) (lo size start stop : Nat)
    (found : gs.findSome? (fit lo size) = some (start,stop)) :
    ∃ g ∈ gs, start = g.1 ∧ lo ≤ start ∧ stop = start + size ∧ stop ≤ g.2 := by
  induction gs with
  | nil => simp at found
  | cons g gs ih =>
    rw [List.findSome?_cons] at found
    by_cases h : lo ≤ g.1 ∧ g.1 + size ≤ g.2
    · simp [fit, h] at found
      obtain ⟨rfl, rfl⟩ := found
      exact ⟨g, by simp, rfl, h.1, rfl, h.2⟩
    · have miss : fit lo size g = none := by simp [fit, h]
      rw [miss] at found
      obtain ⟨x,hx,okx⟩ := ih found
      exact ⟨x,List.mem_cons_of_mem _ hx,okx⟩

private theorem covers_subset {small large : Nat → Prop}
    (sub : ∀ i, small i → large i) (d : Nat) (link : Link)
    (safe : Covers codec bytes large d link) : Covers codec bytes small d link := by
  induction d generalizing link with
  | zero => trivial
  | succ d ih =>
    obtain ⟨p, fits, frameAt, outside, children⟩ := safe
    refine ⟨p, fits, frameAt, fun i hi hit => outside i hi (sub _ hit), ?_⟩
    cases p with
    | leaf => trivial
    | branch links => exact fun c hc => ih c (children c hc)

/-- The live walk must exclude every recovery candidate's frames. A torn
    write selected by the extracted allocator then inherits byte recovery. -/
theorem reuse_recovery (run : Maintained depth name codec s image)
    (gs : List Pair) (lo size : Word) (start stop cut : Nat) (page : DiskPage)
    (len : size.val = (frame codec page).length)
    (safe : ∀ g ∈ gs.map natural, g.2 ≤ image.durable.length ∧
      Free codec s image (fun i => g.1 ≤ i ∧ i < g.2))
    (found : firstFit lo size gs = ok (some (start,stop)))
    (restart : Restart s kind disk next) (tail : Bytes) :
    Recent next.visible s.confirmed ∧
      (load codec (splice image.durable start ((frame codec page).take cut) ++ tail)
        (image.roots next.visible.number)).map View.contents = some next.visible.view.contents := by
  rw [first_fit_exact] at found
  obtain ⟨g,hg,atStart,_,atEnd,within⟩ :=
    found_inside _ _ _ _ _ (Result.ok_injective found)
  obtain ⟨bound,free⟩ := safe g hg
  apply recover_splice run start cut page (by omega) _ restart tail
  intro v hv m link hl
  exact covers_subset (fun i hi => by change start ≤ i ∧ i < start + _ at hi; omega)
    _ _ (free v hv link hl)

/-- The map represents the successful BTreeMap lookups on retained addresses.
    Missing entries and forward references are rejected by relocation_exact. -/
def Rewritten (move : Nat → Word) (limit : Word) (old new : Link) : Prop :=
  ∃ key : Word, old.1 = key.val ∧
    observe (relocate_link key (some (move old.2)) limit) = ok (some new)

def relocated (move : Nat → Word) (a : Nat) : Nat := (move a).val

theorem rewritten_link (h : Rewritten move limit old new) :
    new = moveLink (relocated move) old ∧ new.2 < limit.val := by
  obtain ⟨key,eq,run⟩ := h
  rw [relocation_exact] at run
  have result := Result.ok_injective run
  simp only [Option.bind_some] at result
  split at result
  next lt =>
    obtain rfl := Option.some.inj result
    exact ⟨by simp [moveLink, relocated, eq], lt⟩
  next => contradiction

inductive CopyPage (move : Nat → Word) (limit : Word) : DiskPage → DiskPage → Prop where
  | leaf (rows) : CopyPage move limit (.leaf rows) (.leaf rows)
  | branch (steps : List.Forall₂ (Rewritten move limit) xs ys) :
      CopyPage move limit (.branch xs) (.branch ys)

theorem copy_exact (h : CopyPage move limit old new) :
    new = movePage (relocated move) old := by
  cases h with
  | leaf => rfl
  | branch steps =>
    simp only [movePage, DiskPage.branch.injEq]
    induction steps with
    | nil => rfl
    | cons head _ ih => rw [List.map_cons, (rewritten_link head).1, ih]

/-- The storage contract supplies ordered destinations and the decoded frames
    actually written. The child links and root are outputs of the Rust kernel. -/
theorem compact_read (before after : PageFile) (move : Nat → Word)
    (depth : Nat) (old new : Link) (tree : Page)
    (read : readTree before depth old = some tree)
    (root : Rewritten move limit old new)
    (copied : ∀ a ∈ markTree before depth old.2, ∀ p,
      before[a]?.join = some p → ∃ q,
      after[relocated move a]?.join = some q ∧ CopyPage move (move a) p q)
    (order : ∀ a ∈ markTree before depth old.2, ∀ b ∈ markTree before depth old.2,
      a < b → relocated move a < relocated move b) :
    readTree after depth new = some tree := by
  rw [(rewritten_link root).1]
  apply readTree_relocated before after (relocated move) depth old tree read _ order
  intro a ha p hp
  obtain ⟨q, atDest, steps⟩ := copied a ha p hp
  rw [← copy_exact steps]
  exact atDest

def containsByte (g : Nat × Nat) (i : Nat) := g.1 ≤ i ∧ i < g.2

def occupied (live : List Pair) (i : Nat) : Prop :=
  ∃ p ∈ live, containsByte (natural p) i

/-- Input invariant of the ordered frame walk, including the EOF bound. -/
def ordered (eof : Word) : Word → List Pair → Prop
  | cursor, [] => cursor.val ≤ eof.val
  | cursor, p :: ps =>
    cursor.val ≤ p.1.val ∧ p.1.val < p.2.val ∧ ordered eof p.2 ps

def boundaries (eof : Word) : Word → List Pair → List Pair
  | cursor, [] => [(cursor,eof)]
  | cursor, p :: ps => (cursor,p.1) :: boundaries eof p.2 ps

theorem occupied_after (sorted : ordered eof cursor live) (hit : occupied live i) :
    cursor.val ≤ i := by
  induction live generalizing cursor with
  | nil => simp [occupied] at hit
  | cons p ps ih =>
    obtain ⟨start, positive, tail⟩ := sorted
    obtain ⟨x,hx,inside⟩ := hit
    rcases List.mem_cons.mp hx with rfl | mem
    · exact Nat.le_trans start inside.1
    · exact Nat.le_trans (Nat.le_trans start positive.le) (ih tail ⟨x,mem,inside⟩)

/-- Ordered live input implies each returned interval is bounded and disjoint
    from every live frame, even when the interval budget is exhausted. -/
theorem boundary_safe (sorted : ordered eof cursor live)
    (mem : g ∈ (boundaries eof cursor live).map natural) :
    cursor.val ≤ g.1 ∧ g.2 ≤ eof.val ∧ ∀ i, containsByte g i → ¬ occupied live i := by
  induction live generalizing cursor with
  | nil =>
    simp [boundaries] at mem
    subst g
    simp [natural, occupied]
  | cons p ps ih =>
    obtain ⟨start, positive, tail⟩ := sorted
    rw [boundaries, List.map_cons, List.mem_cons] at mem
    rcases mem with rfl | later
    · have endBound : ∀ (xs : List Pair) (c : Word), ordered eof c xs → c.val ≤ eof.val := by
        intro xs
        induction xs with
        | nil => exact fun _ h => h
        | cons x xs step =>
          intro c h
          exact Nat.le_trans h.1 (Nat.le_trans h.2.1.le (step _ h.2.2))
      refine ⟨Nat.le_refl _, Nat.le_trans positive.le (endBound ps _ tail), ?_⟩
      intro i inside hit
      exact Nat.not_le.mpr inside.2 (occupied_after (cursor := p.1)
        (live := p :: ps) (eof := eof) ⟨Nat.le_refl _,positive,tail⟩ hit)
    · obtain ⟨lower,upper,free⟩ := ih tail later
      refine ⟨Nat.le_trans start (Nat.le_trans positive.le lower), upper, ?_⟩
      intro i inside hit
      obtain ⟨x,hx,atX⟩ := hit
      rcases List.mem_cons.mp hx with rfl | mem
      · exact Nat.not_le.mpr atX.2 (Nat.le_trans lower inside.1)
      · exact free i inside ⟨x,mem,atX⟩

theorem reclaim_reuse_recovery (run : Maintained depth name codec s image)
    (live gs : List Pair) (eof lo size : Word) (start stop cut : Nat) (page : DiskPage)
    (len : size.val = (frame codec page).length)
    (limit : eof.val ≤ image.durable.length)
    (sorted : ordered eof 0#u64 live)
    (walk : Free codec s image (fun i => ¬ occupied live i))
    (allocated : scan (boundaries eof 0#u64 live) 4096 = ok (gs.map natural))
    (found : firstFit lo size gs = ok (some (start,stop)))
    (restart : Restart s kind disk next) (tail : Bytes) :
    Recent next.visible s.confirmed ∧
      (load codec (splice image.durable start ((frame codec page).take cut) ++ tail)
        (image.roots next.visible.number)).map View.contents = some next.visible.view.contents := by
  apply reuse_recovery run gs lo size start stop cut page len _ found restart tail
  rw [scan_exact _ _ (by decide)] at allocated
  intro g mem
  rw [← Result.ok_injective allocated] at mem
  have inList := (List.mem_filter.mp (List.mem_of_mem_take mem)).1
  obtain ⟨_,bound,outside⟩ := boundary_safe sorted inList
  refine ⟨Nat.le_trans bound limit, ?_⟩
  intro v hv m link hl
  exact covers_subset outside _ _ (walk v hv link hl)

/-- Interpret the active-file bit relative to the file that was active before
    compaction. Both choices at the rename barrier are covered. -/
def fileBit (old target : Bool) : Layout → Bool
  | .old => old
  | .compacted => target

theorem compact_recovery (run : Maintained depth name codec s image)
    (pages : s.pages = some file)
    (crash : CompactCrash file (packedFile depth s file) cut disk)
    (fresh : Image)
    (synced : disk.active = .compacted → Copies codec fresh.roots s.candidates [] fresh.durable)
    (candidate : v ∈ s.candidates) (tail : Bytes)
    (old target : Bool) (chosen : compact_target old = ok target) :
    let physical := if fileBit old target disk.active = old then image else fresh
    let survivor := layoutVersion depth s file v disk.active
    let base := selected depth s file disk.active
    ∃ next, Restart base .power ⟨some survivor.view.manifest, disk.activeFile⟩ next ∧
      Invariant depth name next ∧ Recent next.visible s.confirmed ∧
      next.visible.view.contents = v.view.contents ∧
      (load codec (physical.durable ++ tail) (physical.roots next.visible.number)).map
        View.contents = some v.view.contents := by
  rw [target_exact] at chosen
  have eq : (if fileBit old target disk.active = old then image else fresh) =
      activeImage image fresh disk.active := by
    rw [← Result.ok_injective chosen]
    cases disk.active <;> cases old <;> rfl
  rw [eq]
  exact recover_compacting run pages crash fresh synced candidate tail

end PersistCollectionsProofKernel.Maintenance
