import Allocator

namespace PersistCollectionsProofKernel.Maintenance.Allocator
open Aeneas Aeneas.Std Result
open PersistCollections PersistCollections.BPlusTree PersistCollections.BPlusTree.Cow
open PersistCollections.BPlusTree.Cow.Physical

abbrev Span := Nat × Nat

/-- Count occurrences, including duplicate intervals. A set would hide duplicates. -/
def mark (i : Nat) (r : Span) := if r.1 ≤ i ∧ i < r.2 then 1 else 0

def hits (i : Nat) : List Span → Nat
  | [] => 0
  | r::rs => mark i r + hits i rs

theorem hits_append (i : Nat) (xs ys : List Span) :
    hits i (xs ++ ys) = hits i xs + hits i ys := by
  induction xs <;> simp_all [hits,Nat.add_assoc]

theorem hits_sub (i : Nat) {xs ys : List Span} (h : xs.Sublist ys) :
    hits i xs ≤ hits i ys := by
  induction h <;> simp only [hits] <;> omega

theorem hits_zero (i : Nat) (rs : List Span)
    (outside : ∀ r ∈ rs, ¬ containsByte r i) : hits i rs = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have miss := outside r (by simp)
    rw [hits,ih (fun x hx => outside x (by simp [hx]))]
    unfold containsByte at miss; simp [mark,miss]

theorem boundaries_unique (sorted : ordered t cursor live) (i : Nat) :
    hits i ((boundaries t cursor live).map natural) ≤ 1 := by
  induction live generalizing cursor with
  | nil => simp [boundaries,hits,mark]; split <;> omega
  | cons g gs ih =>
    rw [boundaries,List.map_cons,hits]
    have le := ih sorted.2.2
    unfold mark
    split
    next h =>
      have lt : i < g.1.val := h.2
      rw [hits_zero i _ (fun r hr inside =>
        (Nat.not_le.mpr (Nat.lt_trans lt sorted.2.1))
          (Nat.le_trans (boundary_safe sorted.2.2 hr).1 inside.1))]
    next => omega

theorem scan_unique {gs : List Pair} (sorted : ordered t 0#u64 live)
    (scanResult : scan (boundaries t 0#u64 live) 4096 = ok (gs.map natural)) (i : Nat) :
    hits i (gs.map natural) ≤ 1 := by
  rw [scan_exact _ _ (by decide)] at scanResult
  rw [← Result.ok_injective scanResult]
  exact Nat.le_trans (hits_sub i ((List.take_sublist _ _).trans
    List.filter_sublist)) (boundaries_unique sorted i)

theorem grow (h : ordered t cursor live) (le : t.val ≤ u.val) :
    ordered u cursor live := by
  induction live generalizing cursor with
  | nil => exact Nat.le_trans h le
  | cons g gs ih => exact ⟨h.1,h.2.1,ih h.2.2⟩

/-- The residual fragment and new reservation partition the old gap. -/
theorem partition_gap (a b n : Word) (i : Nat)
    (lo : a.val ≤ n.val) (hi : n.val ≤ b.val) :
    hits i ((rest n b).map natural) + mark i (a.val,n.val) = mark i (a.val,b.val) := by
  unfold rest
  split
  next e => subst n; simp [hits]
  next =>
    simp only [List.map_cons,List.map_nil,hits,natural,mark]
    split_ifs <;> omega

structure StateOK (live : List Pair) (t : Word) (gs : List Pair) (used : List Span) : Prop where
  sorted : ordered t 0#u64 live
  safe : Safe live t gs
  outside : ∀ r ∈ used, ∀ i, containsByte r i → ¬ occupied live i
  budget : ∀ i, hits i (gs.map natural) + hits i used ≤ if i < t.val then 1 else 0

theorem initial_state {gs : List Pair} (sorted : ordered t 0#u64 live)
    (scanResult : scan (boundaries t 0#u64 live) 4096 = ok (gs.map natural)) :
    StateOK live t gs [] := by
  have safe := reclaimed sorted scanResult
  refine ⟨sorted,safe,by simp,fun i => ?_⟩
  rw [hits,Nat.add_zero]
  split
  · exact scan_unique sorted scanResult i
  next h =>
    apply Nat.le_of_eq
    apply hits_zero
    intro r hr inside
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hr
    exact h (Nat.lt_of_lt_of_le inside.2 (safe g hg).1)

theorem preserve (inv : StateOK live t gs used)
    (run : allocate ops ([],gs) t l z = ok (some (x,u),c)) :
    StateOK live u (gaps c) ((x.val,x.val + z.val)::used) := by
  obtain ⟨safe,bounds,free⟩ := reservation inv.sorted inv.safe run
  have le : t.val ≤ u.val := by rcases bounds with ⟨_,sum⟩|⟨rfl,_⟩ <;> omega
  refine ⟨grow inv.sorted le,safe,?_,fun i => ?_⟩
  · intro r hr
    rcases List.mem_cons.mp hr with rfl|mem
    · exact free
    · exact inv.outside _ mem
  have old := inv.budget i
  simp only [hits]
  rcases exact_result _ _ _ _ _ _ _ run with ⟨_,eq,out⟩ |
    ⟨pre,post,a,b,n,split,_,_,len,upper,eq,out⟩
  · cases h : U64.checked_add t z with
    | none => simp [h] at eq
    | some y =>
      have spec := U64.checked_add_bv_spec t z
      rw [h] at spec
      simp [h] at eq
      obtain ⟨rfl,rfl⟩ := eq
      have sum : u.val = x.val + z.val := spec.2.1
      simp only [out,List.reverse_nil,List.nil_append,mark]
      split_ifs at * <;> omega
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    have part := partition_gap x b n i (by omega) upper
    rw [← len]
    simp only [out,split,List.reverse_nil,List.nil_append,List.map_append,
      List.map_cons,hits_append,hits,natural] at old ⊢
    omega

/-- One writer, newest reservation first. Each call takes the previous
    cursor's actual residual gaps and tail. No rescan or release in between. -/
inductive Batch (start : Word) (initial : List Pair) :
    Word → List Pair → List Span → Prop where
  | empty : Batch start initial start initial []
  | push : Batch start initial t gs used →
      allocate ops ([],gs) t l z = ok (some (x,u),c) →
      Batch start initial u (gaps c) ((x.val,x.val + z.val)::used)

theorem invariant {initial : List Pair} (sorted : ordered start 0#u64 live)
    (scanResult : scan (boundaries start 0#u64 live) 4096 = ok (initial.map natural))
    (batch : Batch start initial t gs used) : StateOK live t gs used := by
  induction batch with
  | empty => exact initial_state sorted scanResult
  | push _ run ih => exact preserve ih run

def Separate (a b : Span) : Prop := ∀ i, containsByte a i → ¬ containsByte b i

def reserved (rs : List Span) (i : Nat) := ∃ r ∈ rs, containsByte r i

theorem positive (inside : containsByte r i) (mem : r ∈ rs) : 1 ≤ hits i rs := by
  induction rs with
  | nil => contradiction
  | cons x xs ih =>
    rw [hits]
    rcases List.mem_cons.mp mem with rfl|later
    · unfold containsByte at inside
      simp [mark,inside]
    · exact Nat.le_trans (ih later) (Nat.le_add_left _ _)

theorem pairwise (once : ∀ i, hits i rs ≤ 1) : rs.Pairwise Separate := by
  induction rs with
  | nil => exact .nil
  | cons r rs ih =>
    simp only [hits] at once
    refine .cons ?_ (ih (fun i => by have := once i; omega))
    intro s hs i left right
    have pos := positive right hs
    have bound := once i
    unfold containsByte at left
    simp [mark,left] at bound
    omega

/-- Every allocation is disjoint from every other occurrence, even if
    several requests have identical sizes and lower bounds. -/
theorem batch_safe (inv : StateOK live t gs used)
    (walk : Free codec s image (fun i => ¬ occupied live i)) :
    used.Pairwise Separate ∧ Free codec s image (reserved used) ∧
    (∀ g ∈ gs, ∀ r ∈ used, Separate (natural g) r) := by
  refine ⟨pairwise (fun i => ?_),?_,?_⟩
  · have := inv.budget i
    split at this <;> omega
  · intro v hv m link hl
    apply covers_subset _ _ _ (walk v hv link hl)
    rintro i ⟨r,hr,inside⟩
    exact inv.outside r hr i inside
  · intro g hg r hr i left right
    have a := positive left (List.mem_map_of_mem (f := natural) hg)
    have b := positive right hr
    have := inv.budget i
    split at this <;> omega

/-- Arbitrary partial writes inside any combination of the reservations,
    plus an unpublished suffix, preserve every candidate's logical contents. -/
theorem batch_backed {initial : List Pair} (backed : Backed codec s image)
    (walk : Free codec s image (fun i => ¬ occupied live i))
    (sorted : ordered start 0#u64 live)
    (scanResult : scan (boundaries start 0#u64 live) 4096 = ok (initial.map natural))
    (batch : Batch start initial t gs used)
    (writes : Torn (reserved used) image.durable after) (tail : Bytes) :
    used.Pairwise Separate ∧ Backed codec s {image with durable := after ++ tail} := by
  obtain ⟨sep,free,_⟩ := batch_safe (invariant sorted scanResult batch) walk
  refine ⟨sep,?_⟩
  intro v hv
  obtain ⟨bound,read⟩ := torn_backed backed free writes v hv
  refine ⟨Nat.le_trans bound (by simp),fun suffix => ?_⟩
  simp only [List.append_assoc]
  exact read _

/-- A persisted list can also seed the induction. Ordering alone cannot
    establish that its contents are free with respect to candidate roots. -/
theorem from_extents {initial : List Pair} (sorted : ordered start 0#u64 live)
    (valid : ordered start 0#u64 initial)
    (safe : Safe live start initial)
    (batch : Batch start initial t gs used) : StateOK live t gs used := by
  induction batch with
  | push _ run ih => exact preserve ih run
  | empty =>
    refine ⟨sorted,safe,by simp,fun i => ?_⟩
    rw [hits,Nat.add_zero]
    split
    · suffices ∀ (xs : List Pair) (cursor : Word), ordered start cursor xs →
          hits i (xs.map natural) ≤ 1 from this _ _ valid
      intro xs cursor ord
      induction xs generalizing cursor with
      | nil => simp [hits]
      | cons g gs ih =>
        rw [List.map_cons,hits]
        unfold mark
        split
        next h =>
          have lt : i < g.2.val := h.2
          rw [hits_zero i _ (fun r hr inside => by
            obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hr
            exact Nat.not_le.mpr lt (occupied_after ord.2.2 ⟨y,hy,inside⟩))]
        next => exact Nat.zero_add _ ▸ ih _ ord.2.2
    next h =>
      apply Nat.le_of_eq
      apply hits_zero
      intro r hr inside
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hr
      exact h (before_end valid ⟨g,hg,inside⟩)

end PersistCollectionsProofKernel.Maintenance.Allocator
