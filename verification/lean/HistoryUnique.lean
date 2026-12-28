import HistoryNames
import HistoryWindow

namespace PersistCollectionsProofKernel.HistoryUnique
open Aeneas Aeneas.Std Result HistoryNames HistoryWindow HistoryPins
open Maintenance.Allocator.Mutation.Recursive
open ReplicaDecimal Planner.Folding HistoryGc
open PersistCollections.BPlusTree.Cow.Sessions.MVCC

abbrev Digits := List Std.U8

def prefixOK (xs : Digits) :=
  (∀ x ∈ xs, legal x) ∧ (xs.headD 49#u8).val ≠ 48

theorem positive (xs : Digits) (m : Nat) : m ≤ evalDigits xs m := by
  induction xs generalizing m with
  | nil => exact le_refl _
  | cons x xs ih =>
    change m ≤ evalDigits xs (10*m+(x.val-48))
    exact le_trans (by omega) (ih _)

theorem zero_prefix {xs : Digits} (h : prefixOK xs) (zero : evalDigits xs 0 = 0) :
    xs = [] := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    have ne : x.val ≠ 48 := h.2
    have lo := (h.1 x (by simp)).1
    change evalDigits xs (10*0+(x.val-48)) = 0 at zero
    have := positive xs (10*0+(x.val-48))
    omega

theorem strip {xs ys : Digits} {a b : Std.U8} (ha : legal a) (hb : legal b)
    (eq : evalDigits (xs ++ [a]) 0 = evalDigits (ys ++ [b]) 0) :
    evalDigits xs 0 = evalDigits ys 0 ∧ a = b := by
  simp only [evalDigits,List.foldl_append,List.foldl_cons,List.foldl_nil] at *
  unfold legal at ha hb
  constructor
  · omega
  · apply UScalar.eq_of_val_eq; omega

theorem smaller {xs : Digits} {a : Std.U8} (h : prefixOK (xs ++ [a])) :
    prefixOK xs ∧ legal a := by
  refine ⟨⟨fun x hx => h.1 x (by simp [hx]),?_⟩,h.1 a (by simp)⟩
  cases xs with
  | nil => decide
  | cons => exact h.2

theorem prefixes {xs ys : Digits} (hx : prefixOK xs) (hy : prefixOK ys)
    (eq : evalDigits xs 0 = evalDigits ys 0) : xs = ys := by
  induction xs using List.reverseRecOn generalizing ys with
  | nil => exact (zero_prefix hy eq.symm).symm
  | append_singleton xs a ih =>
    rcases List.eq_nil_or_concat ys with rfl | ⟨ys,b,rfl⟩
    · exact zero_prefix hx eq
    · rw [List.concat_eq_append] at hy eq ⊢
      obtain ⟨px,ha⟩ := smaller hx
      obtain ⟨py,hb⟩ := smaller hy
      obtain ⟨same,rfl⟩ := strip ha hb eq
      rw [ih px py same]

theorem before_last {xs : Digits} {a : Std.U8} {g : K} (h : canonical (xs ++ [a]) g) :
    prefixOK xs ∧ legal a := by
  obtain ⟨_,_,head,good,_⟩ := h
  refine ⟨⟨fun x hx => good x (by simp [hx]),?_⟩,good a (by simp)⟩
  cases xs with
  | nil => decide
  | cons x xs =>
    exact head.resolve_left (by simp)

theorem unique {xs ys : Digits} {g : K} (hx : canonical xs g) (hy : canonical ys g) :
    xs = ys := by
  rcases List.eq_nil_or_concat xs with rfl | ⟨xs,a,rfl⟩
  · simp [canonical] at hx
  rcases List.eq_nil_or_concat ys with rfl | ⟨ys,b,rfl⟩
  · simp [canonical] at hy
  rw [List.concat_eq_append] at hx hy
  simp only [List.concat_eq_append]
  obtain ⟨px,ha⟩ := before_last hx
  obtain ⟨py,hb⟩ := before_last hy
  obtain ⟨same,rfl⟩ := strip ha hb (hx.2.2.2.2.trans hy.2.2.2.2.symm)
  rw [prefixes px py same]

-- Names are the byte stems of accepted .delta entries only. Stage files
-- contribute to the sample but never enter the generation namespace.
inductive Entries : List Digits → List FileObservation → Prop where
  | nil : Entries [] []
  | stage {names files} (tail : Entries names files) (size : K) :
      Entries names ((none,size)::files)
  | delta {names files} (tail : Entries names files) (d : Slice Std.U8) (g size : K)
      (call : history_gc.history_number source d.val d.len (d.val.headD 0#u8) = ok (some g)) :
      Entries (d.val::names) ((some g,size)::files)

variable {names : List Digits} {files : List FileObservation}

theorem origin (h : Entries names files) (g : K) (mem : g.val ∈ idsOf files) :
    ∃ d ∈ names, canonical d g := by
  induction h with
  | nil => simp [idsOf] at mem
  | stage _ _ ih => exact ih mem
  | delta _ d k size call ih =>
    change g.val ∈ k.val :: idsOf _ at mem
    rcases List.mem_cons.mp mem with eq | rest
    · have same : g = k := UScalar.eq_of_val_eq eq
      subst k
      exact ⟨_,List.mem_cons_self,(recognized d g).mp call⟩
    · obtain ⟨e,inside,canon⟩ := ih rest
      exact ⟨e,List.mem_cons_of_mem _ inside,canon⟩

theorem generations (h : Entries names files) (distinct : names.Nodup) :
    (idsOf files).Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | stage _ _ ih => exact ih distinct
  | delta tail d g size call ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp distinct
    apply List.nodup_cons.mpr
    refine ⟨?_,ih rest⟩
    intro mem
    obtain ⟨e,inside,canon⟩ := origin tail g mem
    exact fresh ((unique canon ((recognized d g).mp call)) ▸ inside)

theorem directory_gaps {now xs pins o} (h : Checked now xs pins o) (n : K)
    (size : n.val = pins.length) (entries : Entries names files) (distinct : names.Nodup) :
    (sampleOf (observedWindow now o n) files).gaps.val =
      (missing (watermark now.val pins) now.val (idsOf files)).length :=
  gaps_exact h n size files (generations entries distinct)

-- Reuse the same accepted-stem relation within the separate .pin namespace.
-- The length field is ignored by the decoder, so use zero for a lock probe.
def probeFiles (xs : List Probe) : List FileObservation :=
  xs.map fun x => (some x.1,0#u64)

theorem active_unique {xs pins o} (h : Scan xs pins o)
    (distinct : (idsOf (probeFiles xs)).Nodup) : pins.Nodup := by
  induction h with
  | empty => exact List.nodup_nil
  | @step xs pins o prior g free active z probe ih =>
    change (g.val :: idsOf (probeFiles xs)).Nodup at distinct
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp distinct
    cases active with
    | false => exact ih rest
    | true =>
      have absent : g.val ∉ pins := by
        intro mem
        have found := (membership prior g).mp mem
        apply fresh
        exact List.mem_filterMap.mpr ⟨(some g,0#u64), List.mem_map.mpr
          ⟨(g,false),found,rfl⟩,rfl⟩
      simp [List.nodup_append,ih rest]
      rintro a mem rfl
      exact absent mem

theorem distinct_count {now xs pins o} (h : Checked now xs pins o)
    (accepted : Entries names (probeFiles xs)) (distinct : names.Nodup)
    (n : K) (size : n.val = pins.length) :
    n.val = pins.toFinset.card ∧ ∀ g : K, g.val ∈ pins.toFinset ↔ (g,false) ∈ xs := by
  have nd := active_unique (scan h) (generations accepted distinct)
  rw [size,List.toFinset_card_of_nodup nd]
  simp [membership (scan h)]

theorem distinct_choice {now xs pins o} (h : Checked now xs pins o)
    (accepted : Entries names (probeFiles xs)) (distinct : names.Nodup)
    (n : K) (size : n.val = pins.length) (files : List FileObservation)
    (s : ControllerStep.State K) (x : Measurement) (budget : K) :
    ∃ out, directoryTick (observedWindow now o n) files s x budget true = ok out ∧
      decision out = model (nextInput x
        (sampleOf ⟨ReplicaCost.cap (watermark now.val pins),now,
          ReplicaCost.cap pins.toFinset.card⟩ files) budget) s.1 s.2.1 := by
  rw [← (distinct_count h accepted distinct n size).1,size,cardinality h]
  exact HistoryWindow.choice h n size files s x budget

end PersistCollectionsProofKernel.HistoryUnique
