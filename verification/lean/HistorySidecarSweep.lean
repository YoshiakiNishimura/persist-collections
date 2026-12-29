import HistoryDecimal
import HistoryRetrySweep

namespace PersistCollectionsProofKernel.HistorySidecarSweep
open HistorySweep HistoryDelivery HistoryFeedback HistoryPlannedSweep
open HistorySweepLoop HistoryBarrierFeedback HistoryRetention
open Maintenance.Allocator.Mutation.Recursive.HistoryGc
open HistoryPhysical (Disk Visit encoded)
open HistoryLinks (Node)
open HistoryBuckets (Batch build)
open HistoryBlocks (journal)
open HistoryGenerations (recent)
open HistoryHolders (Probes Covered live survivor)
open HistoryRequests (Track plan extend)
open HistoryIntervals (search)
open HistoryPublication (pick select Directory)
open HistoryRows (Fits)
open HistoryStream (Blocks)
open HistoryCheckedStream (decoded rows)
open PersistCollections.BPlusTree.Cow.Sessions (Values run)
open PersistCollections.BPlusTree.Cow.Sessions.MVCC
open PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection
open Aeneas Aeneas.Std Result

def erase (disk : Disk) (events : List (Option K × K)) : Disk :=
  { disk with delta := fun n => if deleted events n then none else disk.delta n }

namespace Paths
open HistoryDecimal
abbrev Name := List Std.U8
abbrev Files := Name → Option HistoryFooter.Bytes

-- Only the initial 's' of "stage-" is needed for disjointness.
def classified (nameBytes : Name) (event : Option K × K) : Prop :=
  match event.1 with
  | some g => ∃ stem, parseName nameBytes false stem = ok (some g)
  | none => nameBytes.headD 0#u8 = 115#u8

-- A directory witness is required only for the inputs. Successful
-- removals inherit classification in order, without reusing an entry.
def candidate (n : Name) (id : Option K) := classified n (id,0#u64)

def eligibleNames (cfg : Context) : List Name → List (Option K) → List Name
  | n::ns,g::gs =>
    let rest := eligibleNames cfg ns gs
    if decide (g.any (fun k => cfg.live k.val) = false ∧
        ∀ k, g = some k → k < cfg.cut ∨ (cfg.empty ∧ k ≥ cfg.current))
    then n::rest else rest
  | _,_ => []

theorem liftNames {names ids cfg events}
    (input : List.Forall₂ candidate names ids)
    (sel : Selection cfg events ids) :
    let removed := (eligibleNames cfg names ids).take events.length
    removed.Sublist names ∧ List.Forall₂ classified removed events := by
  induction sel generalizing names with
  | halt => simp
  | @skip events ids g gate tail ih =>
    cases input with
    | cons matched rest =>
      unfold allowed at gate
      rw [removable_spec] at gate
      simp at gate
      obtain ⟨inc,pair⟩ := ih rest
      simp only [eligibleNames]
      split
      · rename_i h
        simp at h
        grind
      · exact ⟨inc.cons _,pair⟩
  | @take events ids g size gate tail ih =>
    cases input with
    | cons matched rest =>
      unfold allowed at gate
      rw [removable_spec] at gate
      simp at gate
      obtain ⟨inc,pair⟩ := ih rest
      simp only [eligibleNames]
      split
      · exact ⟨inc.cons_cons _,.cons matched pair⟩
      · rename_i h
        simp at h
        grind

theorem same {a b p h u v}
    (x : parseName a p u = ok (some h))
    (y : parseName b p v = ok (some h)) : a = b := by
  obtain ⟨_,i,left⟩ := (exactName _ _ _ _).mp x
  obtain ⟨_,j,right⟩ := (exactName _ _ _ _).mp y
  rw [left] at right
  simp at right
  exact right.2

theorem matchesPath {bytes pin stem g} (parsed : parseName bytes pin stem = ok (some g))
    {n e} (matchEvent : classified n e) :
    bytes = n ↔ pin = false ∧ e.1 = some g := by
  unfold classified at matchEvent
  cases id : e.1 with
  | some k =>
    rw [id] at matchEvent
    obtain ⟨d,okName⟩ := matchEvent
    constructor
    · intro eq
      subst n
      obtain ⟨kind,num⟩ := unambiguous parsed okName
      exact ⟨kind,congrArg some num.symm⟩
    · rintro ⟨rfl,eq⟩
      cases eq
      exact same parsed okName
  | none =>
    rw [id] at matchEvent
    simp only [reduceCtorEq,and_false,iff_false]
    intro eq
    subst n
    obtain ⟨rfl,i,out⟩ := (exactName _ _ _ _).mp parsed
    have canon := (HistoryNames.recognized stem g).mp (parsedFile g pin stem i out)
    generalize stem.val = ds at canon matchEvent
    cases ds with
    | nil => simp [HistoryNames.canonical] at canon
    | cons d ds =>
      have hi := (canon.2.2.2.1 d (by simp)).2
      change d = 115#u8 at matchEvent
      rw [matchEvent] at hi
      change 115 ≤ 57 at hi
      omega

theorem membership {bytes pin stem g} (parsed : parseName bytes pin stem = ok (some g))
    {names events} (linked : List.Forall₂ classified names events) :
    bytes ∈ names ↔ pin = false ∧ deleted events g.val = true := by
  induction linked with
  | nil => simp [deleted]
  | @cons n e ns es h _ ih =>
    rw [List.mem_cons,matchesPath parsed h,ih]
    cases e with
    | mk id size =>
      cases id with
      | none => simp [deleted]
      | some k =>
        have eq : g.val = k.val ↔ k = g :=
          ⟨fun a => UScalar.eq_of_val_eq a.symm,fun a => by rw [a]⟩
        simp [deleted,eq]; tauto

def remove (files : Files) (names : List Name) : Files :=
  fun n => if n ∈ names then none else files n

def represents (files : Files) (disk : Disk) :=
  ∀ n stem g, parseName n false stem = ok (some g) → files n = disk.delta g.val

def Consistent (disk : Disk) (events : List (Option K × K)) :=
  ∀ files names, represents files disk → List.Forall₂ classified names events →
    represents (remove files names) (erase disk events) ∧
    ∀ n stem g, parseName n true stem = ok (some g) → remove files names n = files n

theorem consistent (disk : Disk) (events : List (Option K × K)) : Consistent disk events := by
  intro files names rep linked
  constructor
  · intro n stem g parsed
    simp [remove,membership parsed linked,erase,rep n stem g parsed]
  · intro n stem g parsed
    simp [remove,membership parsed linked]

end Paths

-- Even a batch with no indexed blocks still has its own base.
theorem survives {disk wire c stop s x root bs ds events}
    (chain : Chain disk wire c stop s x root bs ds)
    (keep : ∀ b ∈ bs, deleted events b.base = false) :
    Chain (erase disk events) wire c stop s x root bs ds := by
  induction chain with
  | nil => exact .nil _ _
  | @cons s b x h root bs ds d got link stored one tail ih =>
    have kept : Stored (erase disk events) wire c s b x h :=
      { stored with data := by simp [erase,keep b (by simp),stored.data] }
    exact .cons d got link kept one (ih (fun z hz => keep z (by simp [hz])))

def snapshot (s : Values) (g : K) (bs : List Batch) :=
  run s ((bs.filter (fun b => decide (b.base < g.val))).flatMap Batch.edits)

theorem fromHere {disk wire c stop s x root bs ds}
    (ch : Chain disk wire c stop s x root bs ds) (g : K) (le : g.val ≤ x.generation.val) :
    bs.filter (fun b => decide (b.base < g.val)) = [] ∧
    Chain disk wire c g s x root (recent g.val bs) ds := by
  induction ch with
  | nil => exact ⟨rfl,.nil _ _⟩
  | @cons s b x h root bs ds d got link stored one tail ih =>
    have low := le.trans_eq stored.base
    obtain ⟨empty,rest⟩ := ih (le.trans link.2.2.1.le)
    constructor
    · simp [Nat.not_lt.mpr low,empty]
    · simp only [HistoryGenerations.recent,List.filter_cons,low,decide_true,↓reduceIte]
      exact .cons d got ⟨link.1,le,link.2.2⟩ stored one rest

theorem lower {disk wire c stop s x root bs ds}
    (ch : Chain disk wire c stop s x root bs ds) (g : K)
    (boundary : g = root.generation ∨ g.val ∈ bs.map Batch.base) :
    x.generation.val ≤ g.val := by
  induction ch with
  | nil =>
    rw [boundary.resolve_right (by simp)]
  | cons _ _ link stored _ _ ih =>
    simp only [List.map_cons,List.mem_cons] at boundary
    rcases boundary with h | h | h
    · exact link.2.2.1.le.trans (ih (.inl h))
    · exact (stored.base.trans h.symm).le
    · exact link.2.2.1.le.trans (ih (.inr h))

-- Generations skipped by an arena switch are not snapshot boundaries.
theorem suffix {disk wire c stop s x root bs ds}
    (ch : Chain disk wire c stop s x root bs ds) (g : K)
    (boundary : g = root.generation ∨ g.val ∈ bs.map Batch.base) :
    ∃ y : Node, ∃ dirs : List Directory, y.generation = g ∧ (∀ dir ∈ dirs, dir ∈ ds) ∧
      Chain disk wire c g (snapshot s g bs) y root (recent g.val bs) dirs := by
  induction ch with
  | nil =>
    have eq : g = _ := boundary.resolve_right (by simp)
    exact ⟨_,[],eq.symm,fun _ h => h,.nil _ _⟩
  | @cons s b x h root bs ds d got link stored one tail ih =>
    by_cases same : g.val = b.base
    · have eq : h.prev.generation = g := UScalar.eq_of_val_eq (stored.base.trans same.symm)
      obtain ⟨empty,rest⟩ := fromHere (Chain.cons d got link stored one tail) g (by rw [eq])
      refine ⟨_,_,eq,fun _ h => h,?_⟩
      unfold snapshot
      rw [empty]
      exact rest
    · have bound : g = root.generation ∨ g.val ∈ bs.map Batch.base := by
        simpa [same] using boundary
      obtain ⟨y,dirs,eq,inside,rest⟩ := ih bound
      have lt := link.2.2.1.trans_le (lower tail g bound)
      rw [stored.base] at lt
      refine ⟨y,dirs,eq,fun z hz => List.mem_cons_of_mem _ (inside z hz),?_⟩
      simpa [snapshot,HistoryGenerations.recent,lt,Nat.not_le.mpr lt,run,List.foldl_append] using rest

-- Each publication records its predecessor, not every integer between
-- generations. A capture during a skipped generation is impossible.
inductive Registrations : K → HistoryHolders.Counts → List Batch → Prop where
  | start (g : K) : Registrations g (fun _ => 0) []
  | publish {g c bs} (prior : Registrations g c bs) (next : K) (b : Batch)
      (forward : g.val < next.val) (base : b.base = g.val) :
      Registrations next c (bs ++ [b])
  | capture {g c bs} (prior : Registrations g c bs) :
      Registrations g (HistoryHolders.add c g) bs
  | release {g c bs} (prior : Registrations g c bs) (k : K) (held : live c k) :
      Registrations g (HistoryHolders.dropOne c k) bs

theorem registered {root c bs} (reg : Registrations root c bs) :
    (∃ start, HistoryHolders.Steps start (fun _ => 0) root c) ∧
    ∀ g, live c g → g = root ∨ g.val ∈ bs.map Batch.base := by
  induction reg with
  | start n => exact ⟨⟨n,.start _ _⟩,fun _ h => False.elim (Nat.lt_irrefl 0 h)⟩
  | publish prior next b forward base ih =>
    obtain ⟨⟨start,steps⟩,bound⟩ := ih
    refine ⟨⟨start,.publish steps forward.le⟩,?_⟩
    intro g active
    right
    rw [List.map_append]
    rcases bound g active with rfl | old
    · simp [base]
    · exact List.mem_append_left _ old
  | capture prior ih =>
    obtain ⟨⟨start,steps⟩,bound⟩ := ih
    refine ⟨⟨start,.capture steps _ rfl⟩,?_⟩
    rw [HistoryHolders.acquired]
    exact fun g active => active.elim (bound g) Or.inl
  | release prior k held ih =>
    obtain ⟨⟨start,steps⟩,bound⟩ := ih
    refine ⟨⟨start,.release steps k held⟩,?_⟩
    intro g active
    apply bound g
    simp only [live,HistoryHolders.dropOne] at active ⊢
    split at active <;> omega

theorem notFuture {root c bs} (reg : Registrations root c bs) :
    ∀ g, live c g → g.val ≤ root.val := by
  induction reg with
  | start n => exact fun _ h => False.elim (Nat.lt_irrefl 0 h)
  | publish _ _ _ forward _ ih => exact fun g h => (ih g h).trans forward.le
  | capture _ ih =>
    rw [HistoryHolders.acquired]
    intro g active
    rcases active with h | rfl
    · exact ih g h
    · exact Nat.le_refl _
  | release _ k _ ih =>
    intro g active
    apply ih g
    simp only [live,HistoryHolders.dropOne] at active ⊢
    split at active <;> omega

theorem minimumMember (n : Nat) (pins : List Nat) :
    watermark n pins = n ∨ watermark n pins ∈ pins := by
  induction pins with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    change min x (watermark n xs) = n ∨ min x (watermark n xs) ∈ x::xs
    by_cases h : x ≤ watermark n xs
    · simp [min_eq_left h]
    · rw [min_eq_right (Nat.le_of_not_ge h)]
      exact ih.imp_right (List.mem_cons_of_mem _)

namespace PinDirectory
open Maintenance.Allocator.Mutation.Recursive.Planner.Folding (source)
open HistoryHolders (Counts add dropOne)
open HistoryPins (Probe Scan)

abbrev Stem := Slice Std.U8

def parse (n : Stem) :=
  HistoryDecimal.parseName (n.val ++ HistoryDecimal.suffix true) true n

-- Only ordinary .pin files are represented. Reopening a shared file
-- changes the count but leaves the set of names unchanged.
inductive Trace : K → HistoryHolders.Counts → List Batch → (Stem → Prop) → Prop where
  | start (g : K) (files : Stem → Prop) : Trace g (fun _ => 0) [] files
  | publish {g c bs f} (prior : Trace g c bs f) (next : K) (b : Batch)
      (forward : g.val < next.val) (base : b.base = g.val) :
      Trace next c (bs ++ [b]) f
  | capture {g c bs f} (prior : Trace g c bs f) (n : Stem)
      (i : Nat) (rendered : HistoryDecimal.fill 20 g 22 (HistoryDecimal.suffix true) =
        ok (some (i,n.val ++ HistoryDecimal.suffix true))) :
      Trace g (HistoryHolders.add c g) bs (fun m => f m ∨ m = n)
  | release {g c bs f} (prior : Trace g c bs f) (k : K) (held : live c k) :
      Trace g (dropOne c k) bs f
  | unlink {g c bs f} (prior : Trace g c bs f) (n : Stem) (k : K)
      (found : f n) (id : parse n = ok (some k)) (free : c k = 0) :
      Trace g c bs (fun m => f m ∧ m ≠ n)

theorem present {g c bs f} (trace : Trace g c bs f) :
    Registrations g c bs ∧ ∀ k, live c k → ∃ n, f n ∧ parse n = ok (some k) := by
  induction trace with
  | start g f => exact ⟨.start _,fun _ h => False.elim (Nat.lt_irrefl 0 h)⟩
  | publish _ next b forward base ih => exact ⟨.publish ih.1 next b forward base,ih.2⟩
  | capture _ n i rendered ih =>
    refine ⟨.capture ih.1,?_⟩
    rw [HistoryHolders.acquired]
    intro k h
    rcases h with old | rfl
    · obtain ⟨m,mem,id⟩ := ih.2 k old
      exact ⟨m,.inl mem,id⟩
    · exact ⟨n,.inr rfl,(HistoryDecimal.exactName _ true n _).mpr ⟨rfl,i,rendered⟩⟩
  | release _ k held ih =>
    refine ⟨.release ih.1 k held,?_⟩
    intro j h
    apply ih.2
    simp only [live,dropOne] at h ⊢
    split at h <;> omega
  | unlink _ n k _ id free ih =>
    refine ⟨ih.1,?_⟩
    intro j h
    obtain ⟨m,mem,read⟩ := ih.2 j h
    refine ⟨m,⟨mem,?_⟩,read⟩
    intro eq
    subst m
    rw [id] at read
    simp at read; subst j
    simp [live,free] at h

-- Successful directory traversal, in reverse discovery order. Readers
-- can release a pin between entries but cannot acquire under the anchor.
inductive Pass (a : HistoryHolders.Counts) :
    List Stem → List Probe → HistoryHolders.Counts → List Nat → Option K → List Stem → Prop where
  | start : Pass a [] [] a [] none []
  | release {ns xs c pins o stale} (prior : Pass a ns xs c pins o stale) (k : K) (held : live c k) :
      Pass a ns xs (dropOne c k) pins o stale
  | skip {ns xs c pins o stale} (prior : Pass a ns xs c pins o stale) (n : Stem)
      (bad : parse n = ok none) : Pass a (n::ns) xs c pins o stale
  | probe {ns xs c pins o stale} (prior : Pass a ns xs c pins o stale) (n : Stem) (k : K)
      (id : parse n = ok (some k)) (active : Bool) (z : Option K)
      (lock : history_gc.pin_probe (E := Unit) o k (.Ok (decide (c k = 0))) =
        ok (.Ok (active,z))) :
      Pass a (n::ns) ((k,decide (c k = 0))::xs) c
        (if active then pins ++ [k.val] else pins) z (if active then stale else stale ++ [n])

theorem observed {a ns xs d pins o stale} (pass : Pass a ns xs d pins o stale) :
    Scan xs pins o ∧ Probes a xs d ∧
    ∀ n ∈ ns, ∀ k, parse n = ok (some k) → ∃ flag, (k,flag) ∈ xs := by
  induction pass with
  | start => exact ⟨.empty,.start,by simp⟩
  | release _ k held ih => exact ⟨ih.1,.release ih.2.1 k held,ih.2.2⟩
  | skip _ n bad ih =>
    refine ⟨ih.1,ih.2.1,?_⟩
    intro m mem k id
    rcases List.mem_cons.mp mem with rfl | tail
    · simp [bad] at id
    · exact ih.2.2 m tail k id
  | probe _ n k id active z lock ih =>
    refine ⟨.step ih.1 k _ active z lock,.probe ih.2.1 k,?_⟩
    intro m mem j read
    rcases List.mem_cons.mp mem with rfl | tail
    · rw [id] at read
      simp at read; subst j
      exact ⟨_,List.mem_cons_self⟩
    · obtain ⟨flag,h⟩ := ih.2.2 m tail j read
      exact ⟨flag,List.mem_cons_of_mem _ h⟩

-- Probes can release holders, but no new one can appear before cleanup.
theorem staleFree {a ns xs d pins o stale} (pass : Pass a ns xs d pins o stale) :
    ∀ n ∈ stale, ∃ k, parse n = ok (some k) ∧ d k = 0 := by
  induction pass with
  | start => simp
  | release _ k _ ih =>
    intro n mem
    obtain ⟨j,id,free⟩ := ih n mem
    exact ⟨j,id,by simp [dropOne,free]⟩
  | skip _ _ _ ih => exact ih
  | @probe ns xs c pins o stale prior n k id active z lock ih =>
    cases active with
    | true => exact ih
    | false =>
      have flag := (HistoryPins.probe_spec _ _ _ _ _ lock).1
      have free : c k = 0 := by simpa using flag
      intro m mem
      rcases List.mem_append.mp mem with old | last
      · exact ih m old
      · simp at last
        exact ⟨k,last.symm ▸ id,free⟩

theorem released {g a bs f ns xs d pins o stale}
    (trace : Trace g a bs f) (pass : Pass a ns xs d pins o stale) :
    Trace g d bs f := by
  induction pass with
  | start => exact trace
  | release _ k held ih => exact .release ih k held
  | skip _ _ _ ih => exact ih
  | probe _ _ _ _ _ _ _ ih => exact ih

def clean (f : Stem → Prop) (gone : List Stem) := fun m => f m ∧ m ∉ gone

theorem cleaned {g d bs f} (trace : Trace g d bs f) (gone : List Stem)
    (free : ∀ n ∈ gone, ∃ k, parse n = ok (some k) ∧ d k = 0) :
    Trace g d bs (clean f gone) := by
  induction gone generalizing f with
  | nil =>
    rw [show clean f [] = f by funext m; simp [clean]]
    exact trace
  | cons n ns ih =>
    obtain ⟨k,id,zero⟩ := free n (by simp)
    have step : Trace g d bs (fun m => f m ∧ m ≠ n) := by
      by_cases found : f n
      · exact .unlink trace n k found id zero
      · have eq : (fun m => f m ∧ m ≠ n) = f := by
          funext m
          by_cases h : m = n <;> simp [h,found]
        rw [eq]; exact trace
    have eq : clean f (n::ns) = clean (fun m => f m ∧ m ≠ n) ns := by
      funext m
      simp [clean,and_assoc]
    rw [eq]
    exact ih step (fun m mem => free m (List.mem_cons_of_mem _ mem))

theorem cleanup {g a bs f ns xs d pins o stale}
    (trace : Trace g a bs f) (pass : Pass a ns xs d pins o stale) (count : Nat) :
    Trace g d bs (clean f (stale.take count)) ∧
    ∀ k, live d k → ∃ n, clean f (stale.take count) n ∧ parse n = ok (some k) := by
  have after := cleaned (released trace pass) (stale.take count)
    (fun n mem => staleFree pass n (List.mem_of_mem_take mem))
  exact ⟨after,(present after).2⟩

-- A busy result witnesses a live holder at scan start, even if the
-- corresponding handle closes before the last directory entry.
theorem checked {now a bs f ns xs d pins low stale}
    (trace : Trace now a bs f) (pass : Pass a ns xs d pins low stale) :
    HistoryWindow.Checked now xs pins low := by
  induction pass with
  | start => exact .empty
  | release _ _ _ ih => exact ih
  | skip _ _ _ ih => exact ih
  | @probe ns xs c pins o stale prior n k id active z lock ih =>
    refine .step ih k _ active z lock ((HistoryWindow.valid active k now).mpr ?_)
    intro busy
    have flag := (HistoryPins.probe_spec _ _ _ _ _ lock).1
    have held : live c k := by
      rw [busy] at flag
      simp at flag
      exact Nat.pos_of_ne_zero flag
    have le := (HistoryHolders.bounds (observed prior).2.1 k).1
    exact notFuture (present trace).1 k (Nat.lt_of_lt_of_le held le)

def observation (now : K) (low : Option K) (n : K)
    (samples : List FileObservation) (elapsed : Std.U128) : Observation :=
  ⟨HistoryWindow.observedWindow now low n,samples,0#u64,elapsed⟩

theorem statistics {now a bs f ns xs d pins low stale}
    (trace : Trace now a bs f) (pass : Pass a ns xs d pins low stale)
    (n : K) (size : n.val = pins.length) (samples : List FileObservation)
    (elapsed : Std.U128) (old : Runtime) :
    let o := observation now low n samples elapsed
    o.window.oldest.val = watermark now.val pins ∧
    o.window.oldest.val ≤ now.val ∧
    (planned old o).pins.val = (xs.filter fun p => !p.2).length ∧
    ((HistoryWindow.idsOf samples).Nodup →
      (planned old o).gaps.val =
        (HistoryWindow.missing (watermark now.val pins) now.val (HistoryWindow.idsOf samples)).length) := by
  have h := checked trace pass
  exact ⟨HistoryWindow.window_start h,HistoryWindow.valid_window h,
    size.trans (HistoryWindow.cardinality h),HistoryWindow.gaps_exact h n size samples⟩

end PinDirectory

namespace Paths
open Maintenance.Allocator.Mutation.Recursive.ReplicaCost (cap)

-- Successful metadata observations in Rust iteration order. A later
-- unlink may encounter a different size or an I/O error.
structure Measured where
  path : Name
  generation : Option K
  bytes : K
  accepted : candidate path generation

def samples (rows : List Measured) : List FileObservation :=
  rows.reverse.map (fun r => (r.generation,r.bytes))

theorem origin {rows : List Measured} {g : K}
    (mem : g.val ∈ HistoryWindow.idsOf (samples rows)) :
    ∃ r ∈ rows, ∃ stem, HistoryDecimal.parseName r.path false stem = ok (some g) := by
  obtain ⟨e,inside,matched⟩ := List.mem_filterMap.mp mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp inside
  refine ⟨r,List.mem_reverse.mp hr,?_⟩
  have h := r.accepted
  unfold candidate classified at h
  change r.generation.map UScalar.val = some g.val at matched
  cases eq : r.generation with
  | none => simp [eq] at matched
  | some k =>
    simp [eq] at matched
    have same : k = g := UScalar.eq_of_val_eq matched
    simpa [eq,same] using h

theorem distinctIds (rows : List Measured) (nd : (rows.map Measured.path).Nodup) :
    (HistoryWindow.idsOf (samples rows)).Nodup := by
  induction rows with
  | nil => simp [samples,HistoryWindow.idsOf]
  | cons r rs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    have prior := ih rest
    have eq : samples (r::rs) = samples rs ++ [(r.generation,r.bytes)] := by
      simp [samples]
    rw [eq,HistoryWindow.idsOf,List.filterMap_append]
    have h := r.accepted
    unfold candidate classified at h
    cases e : r.generation with
    | none => simpa [HistoryWindow.idsOf] using prior
    | some g =>
      rw [e] at h
      obtain ⟨stem,parsed⟩ := h
      have missing : g.val ∉ HistoryWindow.idsOf (samples rs) := by
        intro mem
        obtain ⟨s,hs,d,read⟩ := origin mem
        exact fresh (List.mem_map.mpr ⟨s,hs,same read parsed⟩)
      rw [← List.nodup_reverse]
      simp [HistoryWindow.idsOf] at prior missing ⊢
      exact ⟨missing,prior⟩

theorem totals (w : Window) (rows : List Measured) :
    accumulate w (samples rows) = ok
      (cap rows.length, cap (rows.map fun r => r.bytes.val).sum,
        cap (rows.filter fun r => eligibleFile w (r.generation,r.bytes)).length,
        cap (rows.filter fun r => coveredFile w (r.generation,r.bytes)).length) := by
  rw [accumulated]
  simp [totalsOf,samples,List.filter_map,Function.comp_def,List.filter_reverse]

theorem sameForecast {xs ys : List Measured} (perm : xs.Perm ys)
    (old : Runtime) (w : Window) (elapsed : Std.U128) :
    planned old ⟨w,samples xs,0#u64,elapsed⟩ =
      planned old ⟨w,samples ys,0#u64,elapsed⟩ := by
  have p : (samples xs).Perm (samples ys) :=
    ((List.reverse_perm xs).trans (perm.trans (List.reverse_perm ys).symm)).map (fun r : Measured => (r.generation,r.bytes))
  have sample : sampleOf w (samples xs) = sampleOf w (samples ys) := by
    unfold sampleOf totalsOf
    rw [p.length_eq,(p.map fun e => e.2.val).sum_eq,
      (p.filter (eligibleFile w)).length_eq,(p.filter (coveredFile w)).length_eq]
  simp only [planned,sample]

end Paths

namespace Paths
open HistoryOrder (accepts candidatesOf)

-- The successful prefix determines the result even if a deadline or
-- error stops the loop before it reaches the planned budget.
theorem taken {cfg events ids} (sel : Selection cfg events ids) :
    events.map Prod.fst = (ids.filter (accepts cfg)).take events.length := by
  induction sel with
  | halt => simp
  | skip gate _ ih =>
    rw [HistoryOrder.check] at gate
    simp at gate
    simpa [gate] using ih
  | take gate _ ih =>
    rw [HistoryOrder.check] at gate
    simp at gate
    simp [gate,ih]

def deltas (rows : List Measured) := rows.filterMap Measured.generation
def stages (rows : List Measured) := (rows.filter fun r => r.generation.isNone).length

-- The non-incremental branch retains the measured iteration order.
-- Incremental preparation can reorder or prune only the delta portion.
def Prepared (cfg : Context) (rows : List Measured) (oldest : Bool) (ids : List (Option K)) :=
  if oldest then
    ∃ front, HistoryDispatch.Success cfg (deltas rows) front ∧
      ids = candidatesOf front (stages rows)
  else ids = rows.map Measured.generation

def referenceIds (rows : List Measured) (oldest : Bool) :=
  if oldest then candidatesOf (HistoryDispatch.reference (deltas rows)) (stages rows)
  else rows.map Measured.generation

theorem referencePrefix {cfg events ids counts rows oldest}
    (sel : Selection cfg events ids)
    (prior : Prefix cfg (0#u64,0#u64) events counts)
    (prep : Prepared cfg rows oldest ids) :
    events.map Prod.fst =
      ((referenceIds rows oldest).filter (accepts cfg)).take events.length := by
  rw [taken sel]
  cases oldest with
  | false =>
    change ids = _ at prep
    rw [prep]; rfl
  | true =>
    obtain ⟨front,success,rfl⟩ := prep
    have eq := (HistoryDispatch.canonical (stages rows) success).2.2
    have short := HistoryRetention.bounded prior
    have h := congrArg (List.take events.length) eq
    simp only [List.take_take,min_eq_left short] at h
    exact h

theorem oldestFirst {cfg events ids counts rows}
    (sel : Selection cfg events ids)
    (prior : Prefix cfg (0#u64,0#u64) events counts)
    (prep : Prepared cfg rows true ids) :
    (events.map Prod.fst).Pairwise HistoryOrder.before := by
  rw [referencePrefix sel prior prep]
  obtain ⟨front,success,_⟩ := prep
  have nd := (HistoryDispatch.canonical (stages rows) success).1
  have ordered := HistoryOrder.ordered _ (stages rows)
    (HistoryDispatch.strict nd).isChain
  exact (ordered.filter (accepts cfg)).take

end Paths

theorem physical (old : Runtime) (valid : HistoryFeedback.Valid old.schedule)
    {pin root : Node} {retained} (bs : List Batch)
    (path : HistoryRounds.Timeline pin.generation retained (journal (bs.map build)))
    {xs pins low a d files names stale}
    (trace : PinDirectory.Trace root.generation a bs files)
    (listing : ∀ n, files n ↔ n ∈ names)
    (pass : PinDirectory.Pass a names xs d pins low stale)
    (eq : pin.generation = low.getD root.generation)
    (n : K) (size : n.val = pins.length) (rows : List Paths.Measured) (elapsed : Std.U128)
    (orderedPins : List Nat) (perm : pins.Perm orderedPins)
    {disk final : Disk} {wire} (decode : disk.decode = HistoryWire.decode wire)
    (s : Values)
    {c limit} (ds : List Directory)
    (steps : HistoryRetry.Run wire c pin.generation disk s pin (recent pin.generation.val bs) ds final root)
    (fit : ∀ dir ∈ ds, ∀ b ∈ dir.blocks, Fits c limit (HistoryCheckedStream.rows b)) :
    let samples := Paths.samples rows
    let o := PinDirectory.observation root.generation low n samples elapsed
    enabled (planned old o) →
    let ns := ((recent pin.generation.val bs).map Batch.base).reverse
    ∃ i, ∃ settings : HistoryDecision.Settings,
      HistoryLinks.walk (HistoryWords.fetch HistoryTable.crc final.arena) pin.generation root =
        some (pin,ns) ∧
      model (planned old o) old.control.1 old.control.2.1 =
        some (i,code (selected (planned old o))) ∧
      configuredPlan (planned old o) root.generation = ok (settings,ordered (selected (planned old o))) ∧
      (planned old o).pins.val = (xs.filter fun p => !p.2).length ∧
      (∀ reordered, rows.Perm reordered →
        planned old o = planned old ⟨o.window,Paths.samples reordered,0#u64,elapsed⟩) ∧
      ((rows.map Paths.Measured.path).Nodup →
        (planned old o).gaps.val =
          (HistoryWindow.missing pin.generation.val root.generation.val
            (HistoryWindow.idsOf samples)).length) ∧
      (∀ count, PinDirectory.Trace root.generation d bs (PinDirectory.clean files (stale.take count))) ∧
      ∀ (entries : List (HistorySweepLoop.Directory.Entry Unit)) syncErr,
      let cfg := context settings (protect (mode i) root.generation.val orderedPins ns) orderedPins.isEmpty
      ∃ events counts, ∃ err : Option Unit, ∃ next : Runtime,
        Prefix cfg (0#u64,0#u64) events counts ∧
        tick cfg entries old o syncErr = ok
          (match err with
           | some _ => (old,0)
           | none => match syncErr with
             | some _ => (old,1)
             | none => (next,1)) ∧
        counts.1.val = events.length ∧
        (Paths.Prepared cfg rows (ordered (selected (planned old o)))
          (HistorySweepLoop.Directory.ids entries) →
          events.map Prod.fst =
            ((Paths.referenceIds rows (ordered (selected (planned old o)))).filter
              (HistoryOrder.accepts cfg)).take events.length) ∧
        (Paths.Prepared cfg rows true (HistorySweepLoop.Directory.ids entries) →
          (events.map Prod.fst).Pairwise HistoryOrder.before) ∧
        Paths.Consistent final events ∧
        (∀ input, List.Forall₂ Paths.candidate input (HistorySweepLoop.Directory.ids entries) →
          let removed := (Paths.eligibleNames cfg input (HistorySweepLoop.Directory.ids entries)).take events.length
          removed.Sublist input ∧ List.Forall₂ Paths.classified removed events ∧
            (input.Nodup → removed.Nodup) ∧ removed.length = events.length) ∧
        ∀ g : K, live d g →
        ∃ y : Node, ∃ dirs : List Directory, y.generation = g ∧
        ∀ (t : Trace) {ranges points} (tr : Track t.reads ranges points),
        let gs := dirs.map (select (pick (t := t) tr))
        let bases := ((recent g.val bs).map Batch.base).reverse
        let state := snapshot s g (recent pin.generation.val bs)
        Visit (erase final events) (pick (t := t) tr) g root y bases
          (gs.reverse.map (encoded c)) ∧
        ∃ outputs, List.Forall₂ Blocks (gs.map decoded) outputs ∧
        (HistoryVisit.accepted (fun k => search (plan tr) (extend points t.edits) k k)
          g.val bases outputs ↔
          PersistCollections.BPlusTree.Cow.Sessions.MVCC.Valid state
            (run state ((recent g.val bs).flatMap Batch.edits)) t) := by
  intro samples o go ns
  obtain ⟨reg,present⟩ := PinDirectory.present trace
  obtain ⟨scan,ps,observed⟩ := PinDirectory.observed pass
  obtain ⟨start,_,pinCount,gaps⟩ := PinDirectory.statistics trace pass n size samples elapsed old
  have floor : pin.generation.val = watermark root.generation.val pins := by
    rw [eq]
    exact start
  have eq : pin.generation.val = HistoryPins.oldest low root.generation.val := by
    rw [HistoryPins.low scan,floor]
  have covered : Covered a xs := by
    intro k h
    obtain ⟨n,mem,id⟩ := present k h
    exact observed n ((listing n).mp mem) k id
  obtain ⟨safe,ch⟩ := HistoryRetry.interleaved steps
  have pub := HistoryRetrySweep.recovered steps [] (by simp)
  have walk := HistoryChain.exact_walk pub
  have same : (HistoryChain.bases ([] ++ recent pin.generation.val bs) pin).reverse = ns := by
    simp [HistoryChain.bases,ns,HistoryGenerations.recent,List.filter_map,List.filter_filter]
  rw [same] at walk
  have sorted := (HistoryLinks.walk_spec _ _ _ _ _ walk).2.1
  obtain ⟨i,settings,choice,call,_,execute⟩ := HistoryAdaptiveConflicts.conflicts old valid o go
    root.generation scan orderedPins perm ns sorted
  refine ⟨i,settings,walk,choice,call,pinCount,fun _ perm => Paths.sameForecast perm old o.window elapsed,?_,
    fun count => (PinDirectory.cleanup trace pass count).1,?_⟩
  · intro distinct
    rw [floor]
    exact gaps (Paths.distinctIds rows distinct)
  intro entries syncErr
  obtain ⟨events,counts,err,next,prior,sub,_,result,_⟩ := execute entries syncErr
  have kept := survives (events := events) ch (by
    intro b hb
    have mem : b.base ∈ ns := List.mem_reverse.mpr (List.mem_map.mpr ⟨b,hb,rfl⟩)
    have livePin : pin.generation.val ∈ orderedPins := by
      apply perm.mem_iff.mp
      have lt := (HistoryLinks.walk_spec _ _ _ _ _ walk).2.2.1 _ mem
      have lowEq := eq.trans (HistoryPins.low scan root.generation.val)
      rw [lowEq]
      exact (minimumMember _ _).resolve_left (by omega)
    exact preserved prior _ (protected_live (mode i) root.generation.val pin.generation.val
      b.base orderedPins ns sorted (List.mem_reverse.mpr (List.mem_map.mpr ⟨b,hb,rfl⟩))
      livePin (of_decide_eq_true (List.mem_filter.mp hb).2)))
  refine ⟨events,counts,err,next,prior,result,?_,Paths.referencePrefix sub prior,
    Paths.oldestFirst sub prior,Paths.consistent _ _,
    ?_,?_⟩
  · have h := (totals prior (Nat.zero_le _)).1
    change counts.1.val = 0 + events.length at h
    exact h.trans (Nat.zero_add _)
  · intro input linked
    obtain ⟨inc,paired⟩ := Paths.liftNames linked sub
    exact ⟨inc,paired,fun nd => nd.sublist inc,paired.length_eq⟩
  intro g active
  have lowG : pin.generation.val ≤ g.val := by
    rw [eq,HistoryPins.low scan]
    exact watermark_le _ _ _ ((HistoryPins.membership scan g).mpr (survivor ps covered active))
  have boundary := (registered reg).2 g (Nat.lt_of_lt_of_le active (HistoryHolders.bounds ps g).1)
  obtain ⟨y,dirs,gen,inside,rest⟩ := suffix kept g (by
    apply boundary.imp_right
    intro mem
    obtain ⟨b,hb,base⟩ := List.mem_map.mp mem
    exact List.mem_map.mpr ⟨b,List.mem_filter.mpr
      ⟨hb,decide_eq_true (lowG.trans_eq base.symm)⟩,base⟩)
  have collapse : recent g.val (recent pin.generation.val bs) = recent g.val bs := by
    unfold HistoryGenerations.recent
    rw [List.filter_filter]
    congr 1
    funext b
    by_cases h : g.val ≤ b.base
    · simp [h,lowG.trans h]
    · simp [h]
  rw [collapse] at rest
  refine ⟨y,dirs,gen,?_⟩
  intro t ranges points tr
  subst g
  exact HistoryDelivery.conflict (disk := erase final events) bs path scan ps covered eq
    (safe.decode.trans decode) active _ t tr dirs rest (fun dir mem => fit dir (inside dir mem))

end PersistCollectionsProofKernel.HistorySidecarSweep
