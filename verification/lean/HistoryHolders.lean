import HistoryUnique
import HistoryRounds

namespace PersistCollectionsProofKernel.HistoryHolders
open HistorySweep (K)
open HistoryRounds (Activity Timeline)
open HistoryPins (Probe Scan)

abbrev Counts := K → Nat
def live (c : Counts) (g : K) := 0 < c g

def add (c : Counts) (k : K) : Counts := fun g => if g = k then c g + 1 else c g
def dropOne (c : Counts) (k : K) : Counts := fun g => if g = k then c g - 1 else c g

theorem acquired (c : Counts) (k : K) :
    live (add c k) = fun g => live c g ∨ g = k := by
  funext g
  by_cases e : g = k <;> simp [live,add,e]

theorem shared {c : Counts} {k : K} (many : 1 < c k) :
    live (dropOne c k) = live c := by
  funext g
  by_cases e : g = k
  · subst g; simp [live,dropOne]; omega
  · simp [live,dropOne,e]

theorem last {c : Counts} {k : K} (one : c k = 1) :
    live (dropOne c k) = fun g => live c g ∧ g ≠ k := by
  funext g
  by_cases e : g = k <;> simp [live,dropOne,e,one]

inductive Steps : K → Counts → K → Counts → Prop where
  | start (n c) : Steps n c n c
  | publish {n c m d next} (prior : Steps n c m d)
      (forward : m.val ≤ next.val) : Steps n c next d
  | capture {n c m d} (prior : Steps n c m d) (k : K) (checked : k = m) :
      Steps n c m (add d k)
  | release {n c m d} (prior : Steps n c m d) (k : K) (held : live d k) :
      Steps n c m (dropOne d k)

theorem refine {n c m d} (steps : Steps n c m d) : Activity n (live c) m (live d) := by
  induction steps with
  | start => exact .start _ _
  | publish _ le ih => exact .publish ih le
  | capture _ k eq ih => rw [acquired]; exact .capture ih k eq
  | @release _ d _ k held ih =>
    unfold live at held
    by_cases h : d k = 1
    · rw [last h]; exact .release ih k
    · rw [shared (show 1 < d k by omega)]; exact ih

-- Under the exclusive anchor readers may close files between probes.
-- A successful exclusive lock means precisely zero shared holders.
inductive Probes (initial : Counts) : List Probe → Counts → Prop where
  | start : Probes initial [] initial
  | release {xs c} (prior : Probes initial xs c) (k : K) (held : live c k) :
      Probes initial xs (dropOne c k)
  | probe {xs c} (prior : Probes initial xs c) (k : K) :
      Probes initial ((k,decide (c k = 0)) :: xs) c

theorem bounds {a xs d} (ps : Probes a xs d) (g : K) :
    d g ≤ a g ∧ ((g,false) ∈ xs → live a g) ∧ ((g,true) ∈ xs → d g = 0) := by
  induction ps with
  | start => simp
  | release _ k _ ih =>
    obtain ⟨le,busy,free⟩ := ih
    refine ⟨?_,busy,?_⟩
    · unfold dropOne; split <;> omega
    · intro h; simp [dropOne,free h]
  | @probe xs c _ k ih =>
    obtain ⟨le,busy,free⟩ := ih
    refine ⟨le,?_,?_⟩
    · intro h
      rcases List.mem_cons.mp h with eq|mem
      · have e := congrArg Prod.fst eq
        change g = k at e
        subst k
        simp at eq
        unfold live; omega
      · exact busy mem
    · intro h
      rcases List.mem_cons.mp h with eq|mem
      · have e := congrArg Prod.fst eq
        change g = k at e
        subst k
        simpa using eq
      · exact free mem

def Covered (a : Counts) (xs : List Probe) :=
  ∀ g, live a g → ∃ flag, (g,flag) ∈ xs

theorem survivor {a xs d} (ps : Probes a xs d) (all : Covered a xs)
    {g : K} (held : live d g) : (g,false) ∈ xs := by
  have h := bounds ps g
  obtain ⟨flag,mem⟩ := all g (Nat.lt_of_lt_of_le held h.1)
  cases flag with
  | false => exact mem
  | true => exact False.elim ((Nat.ne_of_gt held) (h.2.2 mem))

open PersistCollections.BPlusTree.Cow.Sessions.MVCC
open PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection
open PersistCollections.BPlusTree.Cow.Sessions (Values)

theorem transition {b retained full} (path : Timeline b retained full)
    {xs pins o ys next z} (previous : Scan xs pins o) (fresh : Scan ys next z)
    {a c d f now after} (first : Probes a xs c) (covered : Covered a xs)
    (steps : Steps now c after d) (second : Probes d ys f)
    (start : b.val = HistoryPins.oldest o now.val)
    (floor : K) (finish : floor.val = HistoryPins.oldest z after.val) :
    Timeline floor retained full := by
  obtain ⟨forward,origin⟩ := HistoryRounds.registration (refine steps)
  have acquired : ∀ g : K, (g,false) ∈ ys → (g,false) ∈ xs ∨ now.val ≤ g.val := by
    intro g busy
    exact (origin g ((bounds second g).2.1 busy)).imp_left (survivor first covered)
  exact (HistoryRounds.advance_scan path previous fresh now after forward acquired
    start floor finish).1

theorem conflict {floor retained full} (path : Timeline floor retained full)
    {xs pins o a d now} (scan : Scan xs pins o) (ps : Probes a xs d)
    (covered : Covered a xs) (eq : floor.val = HistoryPins.oldest o now)
    {g : K} (held : live d g) (s : Values) (t : Trace) (q : Query t) :
    HistoryValid s (((needed g.val retained).filter (intersects q)).map Segment.rows) t ↔
      Valid s (current s ((needed g.val full).map Segment.rows)) t := by
  have le : floor.val ≤ g.val := by
    rw [eq,HistoryPins.low scan]
    exact watermark_le _ _ _ ((HistoryPins.membership scan g).mpr (survivor ps covered held))
  exact HistoryRounds.interleaved path g.val le s t q

-- Removing stale pin files before releasing the anchor preserves every
-- remaining holder, even if the stale list contains repeated generations.
def cleanup (present : K → Prop) (stale : List K) (g : K) :=
  present g ∧ g ∉ stale

theorem cleanup_safe {a xs d} (ps : Probes a xs d)
    {present : K → Prop} (registered : ∀ g, live a g → present g)
    {stale : List K} (exclusive : ∀ g ∈ stale, (g,true) ∈ xs)
    {g : K} (held : live d g) : cleanup present stale g := by
  obtain ⟨le,_,free⟩ := bounds ps g
  exact ⟨registered g (Nat.lt_of_lt_of_le held le),
    fun mem => (Nat.ne_of_gt held) (free (exclusive g mem))⟩

open Aeneas Aeneas.Std Result HistoryUnique HistoryNames HistoryWindow

theorem present_id {names files} (entries : Entries names files)
    {digits g} (mem : digits ∈ names) (canon : canonical digits g) :
    g.val ∈ idsOf files := by
  induction entries with
  | nil => simp at mem
  | stage _ _ ih => exact ih mem
  | delta _ d k size call ih =>
    change g.val ∈ k.val :: idsOf _
    rcases List.mem_cons.mp mem with eq | rest
    · subst digits
      have same := (recognized d g).mpr canon
      rw [call] at same
      have e : k = g := by simpa using same
      simp [e]
    · exact List.mem_cons_of_mem _ (ih rest)

theorem probed {xs : List Probe} {g : K} (mem : g.val ∈ idsOf (probeFiles xs)) :
    ∃ flag, (g,flag) ∈ xs := by
  induction xs with
  | nil => simp [idsOf,probeFiles] at mem
  | cons x xs ih =>
    change g.val ∈ x.1.val :: idsOf (probeFiles xs) at mem
    rcases List.mem_cons.mp mem with eq | rest
    · exact ⟨x.2, List.mem_cons.mpr (.inl (by rw [UScalar.eq_of_val_eq eq]))⟩
    · obtain ⟨flag,h⟩ := ih rest
      exact ⟨flag,List.mem_cons_of_mem _ h⟩

theorem coverage {a : Counts} {names xs} (entries : Entries names (probeFiles xs))
    (registered : ∀ g, live a g → ∃ d ∈ names, canonical d g) : Covered a xs := by
  intro g held
  obtain ⟨d,mem,canon⟩ := registered g held
  exact probed (present_id entries mem canon)

theorem census {a xs d pins o names} (ps : Probes a xs d) (scan : Scan xs pins o)
    (entries : Entries names (probeFiles xs)) (distinct : names.Nodup)
    (registered : ∀ g, live a g → ∃ digits ∈ names, canonical digits g) :
    pins.Nodup ∧ ∀ g : K, (live d g → g.val ∈ pins) ∧ (g.val ∈ pins → live a g) := by
  refine ⟨active_unique scan (generations entries distinct),?_⟩
  intro g
  rw [HistoryPins.membership scan]
  exact ⟨survivor ps (coverage entries registered),(bounds ps g).2.1⟩

end PersistCollectionsProofKernel.HistoryHolders
