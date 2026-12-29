import HistoryLinks

namespace PersistCollectionsProofKernel.HistoryPins
open Aeneas Aeneas.Std Result
open PersistCollections.BPlusTree.Cow.Sessions (Values)
open PersistCollections.BPlusTree.Cow.Sessions.MVCC
open PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection
abbrev K := Std.U64
abbrev Probe := K × Bool

def oldest (o : Option K) (n : Nat) := o.elim n (fun g => min g.val n)

theorem failed {E : Type} (o : Option K) (g : K) (e : E) :
    history_gc.pin_probe o g (.Err e) = ok (.Err e) := by rfl

theorem unlocked (o : Option K) (g : K) :
    history_gc.pin_probe (E := Unit) o g (.Ok true) = ok (.Ok (false,o)) := by rfl

theorem busy (o : Option K) (g : K) :
    ∃ z, history_gc.pin_probe (E := Unit) o g (.Ok false) = ok (.Ok (true,z)) ∧
      ∀ n, oldest z n = min g.val (oldest o n) := by
  cases o with
  | none => exact ⟨some g,rfl,fun _ => rfl⟩
  | some x =>
    have lt : x < g ↔ x.val < g.val := Iff.rfl
    simp [history_gc.pin_probe,lt]
    split <;> refine ⟨_,rfl,?_⟩ <;> intro n <;> simp [oldest] <;> omega

-- Successful observations are listed in reverse discovery order. A false
-- exclusive result is WouldBlock, distinct from an I/O failure.
inductive Scan : List Probe → List Nat → Option K → Prop where
  | empty : Scan [] [] none
  | step {xs pins o} (prior : Scan xs pins o) (g : K) (exclusive active : Bool)
      (z : Option K) (probe : history_gc.pin_probe (E := Unit) o g (.Ok exclusive) =
        ok (.Ok (active,z))) :
      Scan ((g,exclusive)::xs) (if active then pins ++ [g.val] else pins) z

theorem probe_spec (o : Option K) (g : K) (exclusive active : Bool) (z : Option K)
    (h : history_gc.pin_probe (E := Unit) o g (.Ok exclusive) = ok (.Ok (active,z))) :
    active = !exclusive ∧ ∀ n, oldest z n =
      if active then min g.val (oldest o n) else oldest o n := by
  cases exclusive with
  | true =>
    rw [unlocked] at h
    simp at h
    obtain ⟨rfl,rfl⟩ := h
    simp
  | false =>
    obtain ⟨v,e,lo⟩ := busy o g
    rw [e] at h
    simp at h
    obtain ⟨rfl,rfl⟩ := h
    simp [lo]

theorem membership {xs pins o} (h : Scan xs pins o) (g : K) :
    g.val ∈ pins ↔ (g,false) ∈ xs := by
  induction h with
  | empty => simp
  | step prior k free active z probe ih =>
    have sel := (probe_spec _ _ _ _ _ probe).1
    have eq : g.val = k.val ↔ g = k :=
      ⟨fun h => UScalar.eq_of_val_eq h, fun h => by rw [h]⟩
    cases free <;> simp [sel,ih,eq,or_comm]

theorem low {xs pins o} (h : Scan xs pins o) (n : Nat) :
    oldest o n = watermark n pins := by
  induction h generalizing n with
  | empty => rfl
  | step prior k free active z probe ih =>
    rw [(probe_spec _ _ _ _ _ probe).2,ih]
    cases active
    · rfl
    · simp only [watermark, List.foldr_append, List.foldr_cons, List.foldr_nil, ↓reduceIte]
      have aux (ps : List Nat) : min k.val (ps.foldr min n) = ps.foldr min (min k.val n) := by
        induction ps with
        | nil => rfl
        | cons x xs ih' => simp only [List.foldr_cons]; rw [← ih']; omega
      exact aux _

theorem discovered_equivalent {xs pins o} (scan : Scan xs pins o)
    (ordered : List Nat) (perm : pins.Perm ordered) (g : K) (busyPin : (g,false) ∈ xs)
    {ctx : HistorySweep.Context} {c final : HistorySweep.Counts} {events}
    (run : HistorySweep.Prefix ctx c events final) (strategy : Strategy)
    (chain : List Nat) (bound : ctx.live = protect strategy ctx.current.val ordered chain)
    (sorted : chain.Pairwise (· > ·)) (log : List Segment)
    (complete : ∀ z ∈ log, g.val ≤ z.base → z.base ∈ chain)
    (s : Values) (t : Trace) (q : Query t) :
    HistoryValid s (((needed g.val (HistorySweep.remaining events log)).filter
      (intersects q)).map Segment.rows) t ↔
      Valid s (current s ((needed g.val log).map Segment.rows)) t :=
  HistorySweep.prefix_equivalent run strategy ordered chain bound g.val
    (perm.mem_iff.mp ((membership scan g).mpr busyPin)) sorted log complete s t q

-- The anchor excludes re-subscription during this pass only.
theorem paced_cleanup {xs pins o} (scan : Scan xs pins o)
    (stable : ∀ g, (g,true) ∈ xs → (g,false) ∉ xs)
    (cap n : Nat) :
    let pending := (xs.filter (fun p => p.2)).take cap
    pending.length ≤ cap ∧ oldest o n = watermark n pins ∧
      ∀ p ∈ pending, p.1.val ∉ pins := by
  refine ⟨by simp, low scan n, ?_⟩
  rintro ⟨g,b⟩ hp
  obtain ⟨hm,hb⟩ := List.mem_filter.mp (List.mem_of_mem_take hp)
  change b = true at hb
  subst b
  exact fun h => stable g hm ((membership scan g).mp h)

-- Relative and full paths resolve to the same locked files. The
-- environmental premise concerns only probes actually made this pass.
theorem relativeCleanup (ids : List K) (relative full : K → Bool)
    (same : ∀ g ∈ ids, relative g = full g)
    {pins o} (scan : Scan (ids.map fun g => (g, full g)) pins o)
    (cap : Nat) :
    let pending := ((ids.map fun g => (g, relative g)).filter Prod.snd).take cap
    pending = ((ids.map fun g => (g, full g)).filter Prod.snd).take cap ∧
      ∀ p ∈ pending, p.1.val ∉ pins := by
  have eq : ids.map (fun g => (g, relative g)) = ids.map (fun g => (g, full g)) := by
    apply List.map_congr_left
    intro g hg
    simp [same g hg]
  have stable : ∀ g, (g,true) ∈ ids.map (fun i => (i, full i)) →
      (g,false) ∉ ids.map (fun i => (i, full i)) := by
    simp only [List.mem_map, Prod.mk.injEq]
    rintro g ⟨_, _, rfl, ht⟩ ⟨_, _, rfl, hf⟩
    simp_all
  rw [eq]
  exact ⟨rfl, (paced_cleanup scan stable cap 0).2.2⟩

-- Once the paced stale queue is full, either successful lock outcome
-- for a dominated, non-future generation has the same observable state.
theorem skipDominated (lo g current : K) (exclusive active : Bool) (z : Option K)
    (prior : lo.val ≤ g.val) (valid : g.val ≤ current.val)
    (pending : List K) (cap : Nat) (full : pending.length = cap)
    (probe : history_gc.pin_probe (E := Unit) (some lo) g (.Ok exclusive) =
      ok (.Ok (active,z))) :
    (active = true → g.val ≤ current.val) ∧
    (∀ n, oldest z n = oldest (some lo) n) ∧
    (pending ++ (if active then [] else [g])).take cap = pending := by
  refine ⟨fun _ => valid, ?_, ?_⟩
  · intro n
    rw [(probe_spec _ _ _ _ _ probe).2 n]
    simp [oldest]
    exact fun _ => Or.inl prior
  · rw [← full, List.take_left]

end PersistCollectionsProofKernel.HistoryPins
