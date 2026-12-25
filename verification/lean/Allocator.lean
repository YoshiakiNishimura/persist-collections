import PageWrite

namespace PersistCollectionsProofKernel.Maintenance.Allocator
open Aeneas Aeneas.Std Result
open PersistCollections PersistCollections.BPlusTree PersistCollections.BPlusTree.Cow
open PersistCollections.BPlusTree.Cow.Physical

/-- Reverse prefix and uninspected suffix of the Rust Vec cursor. -/
abbrev Cursor := List Pair × List Pair

def ops : GapCursor Cursor where
  advance
    | (prev,[]) => ok (none,(prev,[]))
    | (prev,g::gs) => ok (some g,(g::prev,gs))
  consume c n := match c with
    | ([],_) => ok c
    | (g::prev,gs) => match n with
      | none => ok (prev,gs)
      | some a => ok (prev,(a,g.2)::gs)

def gaps (c : Cursor) := c.1.reverse ++ c.2

def rest (n b : Word) : List Pair := if n = b then [] else [(n,b)]

theorem total (a b l z : Word) : ∃ r, reuse_gap a b l z = ok r := by
  unfold reuse_gap
  split
  · exact ⟨_,rfl⟩
  · cases h : U64.checked_add a z <;> simp [lift]; split <;> simp

theorem step (prev gs : List Pair) (a b t l z : Word) :
    allocate ops (prev,(a,b)::gs) t l z = (do
      let r ← reuse_gap a b l z
      match r with
      | none => allocate ops ((a,b)::prev,gs) t l z
      | some (x,n) => ok (some (x,t),(prev,rest n b ++ gs))) := by
  unfold allocate allocate_loop
  rw [loop]
  obtain ⟨r,h⟩ := total a b l z
  cases r with
  | none => simp only [allocate_loop.body,ops,h,bind_ok,uncurry]
  | some p =>
    obtain ⟨x,n⟩ := p
    by_cases e : n = b <;> simp [allocate_loop.body,ops,h,uncurry,rest,e]

theorem eof (prev : List Pair) (t l z : Word) :
    allocate ops (prev,[]) t l z =
      ok ((U64.checked_add t z).map (fun n => (t,n)),(prev,[])) := by
  unfold allocate allocate_loop
  rw [loop]
  cases h : U64.checked_add t z <;> simp [allocate_loop.body,ops,h,uncurry,lift]

def Miss (l z : Word) (gs : List Pair) :=
  ∀ g ∈ gs, fit l.val z.val (natural g) = none

/-- The actual loop either exhausts all extents or changes exactly the first fit. -/
theorem exact_result (prev gs : List Pair) (t l z : Word) (r : Option Pair) (c : Cursor)
    (run : allocate ops (prev,gs) t l z = ok (r,c)) :
    (Miss l z gs ∧ r = (U64.checked_add t z).map (fun n => (t,n)) ∧
      gaps c = prev.reverse ++ gs) ∨
    ∃ (pre post : List Pair) (a b n : Word), gs = pre ++ (a,b)::post ∧ Miss l z pre ∧
      l.val ≤ a.val ∧ n.val = a.val + z.val ∧ n.val ≤ b.val ∧
      r = some (a,t) ∧ gaps c = prev.reverse ++ pre ++ rest n b ++ post := by
  induction gs generalizing prev with
  | nil =>
    rw [eof] at run
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
    exact .inl ⟨by simp [Miss],rfl,rfl⟩
  | cons g gs ih =>
    obtain ⟨a,b⟩ := g
    obtain ⟨ans,h⟩ := total a b l z
    have spec := reuse_exact a b l z
    rw [h,observe_ok] at spec
    have eq := Result.ok_injective spec
    rw [step,h,bind_ok] at run
    cases ans with
    | none =>
      have miss : fit l.val z.val (natural (a,b)) = none := eq.symm
      rcases ih _ run with ⟨m,e,f⟩ | ⟨pre,post,x,y,n,u,m,v,w,k,e,f⟩
      · exact .inl ⟨by simp [Miss,miss]; exact fun a b => m (a,b),e,
          by simpa using f⟩
      · refine .inr ⟨(a,b)::pre,post,x,y,n,by rw [u]; rfl,?_,v,w,k,e,?_⟩
        · simp [Miss,miss]; exact fun a b => m (a,b)
        · simpa using f
    | some p =>
      obtain ⟨x,n⟩ := p
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective run)
      simp only [Option.map_some,natural,fit] at eq
      split at eq
      next okfit =>
        obtain ⟨xa,ne⟩ := Prod.mk.inj (Option.some.inj eq)
        have same : x = a := by scalar_tac
        subst x
        exact .inr ⟨[],gs,a,b,n,rfl,by simp [Miss],okfit.1,ne,by omega,rfl,
          by simp [gaps]⟩
      next => contradiction

def Safe (live : List Pair) (t : Word) (gs : List Pair) : Prop :=
  ∀ g ∈ gs, g.2.val ≤ t.val ∧ ∀ i, containsByte (natural g) i → ¬ occupied live i

theorem reclaimed (sorted : ordered t 0#u64 live)
    (scanResult : scan (boundaries t 0#u64 live) 4096 = ok (gs.map natural)) :
    Safe live t gs := by
  rw [scan_exact _ _ (by decide)] at scanResult
  intro g hg
  have mem := List.mem_map_of_mem (f := natural) hg
  rw [← Result.ok_injective scanResult] at mem
  exact (boundary_safe sorted (List.mem_filter.mp (List.mem_of_mem_take mem)).1).2

theorem before_end (sorted : ordered t cursor live) (hit : occupied live i) : i < t.val := by
  have bound : ∀ {x xs}, ordered t x xs → x.val ≤ t.val := by
    intro x xs
    induction xs generalizing x with
    | nil => exact id
    | cons p ps ih =>
      intro h
      exact Nat.le_trans (Nat.le_trans h.1 h.2.1.le) (ih h.2.2)
  induction live generalizing cursor with
  | nil => simp [occupied] at hit
  | cons p ps ih =>
    obtain ⟨g,hg,inside⟩ := hit
    rcases List.mem_cons.mp hg with rfl | mem
    · exact Nat.lt_of_lt_of_le inside.2 (bound sorted.2.2)
    · exact ih sorted.2.2 ⟨g,mem,inside⟩

theorem reservation (sorted : ordered t 0#u64 live) (safe : Safe live t gs)
    (run : allocate ops ([],gs) t l z = ok (some (x,u),c)) :
    Safe live u (gaps c) ∧
    ((x = t ∧ u.val = t.val + z.val) ∨
      (u = t ∧ l.val ≤ x.val ∧ x.val + z.val ≤ t.val)) ∧
    ∀ i, x.val ≤ i ∧ i < x.val + z.val → ¬ occupied live i := by
  rcases exact_result _ _ _ _ _ _ _ run with ⟨_,eq,out⟩ |
    ⟨pre,post,a,b,n,split,_,low,len,upper,eq,out⟩
  · have spec := U64.checked_add_bv_spec t z
    cases h : U64.checked_add t z with
    | none => simp [h] at eq
    | some y =>
      rw [h] at spec
      simp [h] at eq
      obtain ⟨rfl,rfl⟩ := eq
      have sum : u.val = x.val + z.val := spec.2.1
      refine ⟨?_,.inl ⟨rfl,sum⟩,fun i hi hit => Nat.not_le.mpr (before_end sorted hit) hi.1⟩
      simp only [List.reverse_nil,List.nil_append] at out
      rw [out]
      intro g hg
      exact ⟨Nat.le_trans (safe g hg).1 (by omega),(safe g hg).2⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    subst gs
    have orig := safe (x,b) (by simp)
    change b.val ≤ u.val ∧ _ at orig
    refine ⟨?_,.inr ⟨rfl,low,by omega⟩,fun i hi => orig.2 i ⟨hi.1,by simp [natural]; omega⟩⟩
    rw [out]
    intro g hg
    simp only [List.reverse_nil,List.nil_append,List.mem_append] at hg
    rcases hg with (hp | hr) | hp
    · exact safe g (by simp [hp])
    · unfold rest at hr
      split at hr
      · contradiction
      simp at hr
      subst g
      exact ⟨orig.1,fun i hi => orig.2 i ⟨Nat.le_trans (show x.val ≤ n.val by omega) hi.1,hi.2⟩⟩
    · exact safe g (by simp [hp])

/-- Every byte cut, including zero and the complete write, preserves all
    protected versions. The prefix length is the allocator high-water mark. -/
theorem cut_safe (backed : Backed codec s image)
    (walk : Free codec s image (fun i => ¬ occupied live i))
    (sorted : ordered t 0#u64 live) (safe : Safe live t gs)
    (endPos : t.val = image.durable.length)
    (run : allocate ops ([],gs) t l z = ok (some (x,u),c))
    (p : DiskPage) (len : z.val = (frame codec p).length) (cut : Nat) :
    Free codec s image (fun i => x.val ≤ i ∧ i < x.val + z.val) ∧
    Backed codec s {image with durable := splice image.durable x.val ((frame codec p).take cut)} := by
  obtain ⟨_,cases',outside⟩ := reservation sorted safe run
  have free : Free codec s image (fun i => x.val ≤ i ∧ i < x.val + z.val) := by
    intro v hv m link hl
    exact covers_subset outside _ _ (walk v hv link hl)
  refine ⟨free,?_⟩
  rcases cases' with ⟨rfl,_⟩ | ⟨_,_,fits⟩
  · rw [endPos]
    simp only [splice,List.take_length,List.drop_eq_nil_of_le (Nat.le_add_right _ _),
      List.append_nil]
    intro v hv
    obtain ⟨bound,read⟩ := backed v hv
    refine ⟨by simp; omega,fun suffix => ?_⟩
    simp only [List.append_assoc]
    exact read _
  · rw [len] at free fits
    exact torn_backed backed free (splice_torn _ _ _ cut (by omega))

/-- Compose the reclaim scan, extracted allocator and extracted writer.
    No premise that the chosen reservation is free or that decoding succeeds. -/
theorem reclaim_allocate_write (maintained : Maintained depth name codec s image)
    (walk : Free codec s image (fun i => ¬ occupied live i))
    (sorted : ordered t 0#u64 live)
    (scanResult : scan (boundaries t 0#u64 live) 4096 = ok (gs.map natural))
    (endPos : t.val = image.durable.length)
    (run : allocate ops ([],gs) t l z = ok (some (x,u),c))
    (p : DiskPage) (len : z.val = (frame codec p).length)
    (saved : PageWrite.place codec image.durable x.val first p = some (out,link))
    (cut : Nat) :
    Backed codec s {image with durable := out} ∧
    Backed codec s {image with durable := splice image.durable x.val ((frame codec p).take cut)} ∧
    ∃ rest, read_frame (PageRead.input codec) out x u =
      ok (.Ok (p,PageRead.word (x.val + (frame codec p).length)),rest) := by
  have safe := reclaimed sorted scanResult
  have all := cut_safe maintained.invariant.2 walk sorted safe endPos run p len
  have layout := (PageWrite.place_spec _ _ _ _ _ saved).1
  refine ⟨?_,(all cut).2,PageWrite.placed_read _ _ _ _ _ _ ?_ saved⟩
  · rw [layout]
    simpa only [List.take_length] using (all (frame codec p).length).2
  · rw [layout]
    simp only [splice,List.length_append,List.length_take,List.length_drop]
    rcases (reservation sorted safe run).2.1 with ⟨rfl,h⟩ | ⟨rfl,_,h⟩ <;> omega


theorem terminates (prev gs : List Pair) (t l z : Word) :
    ∃ r c, allocate ops (prev,gs) t l z = ok (r,c) := by
  induction gs generalizing prev with
  | nil => exact ⟨_,_,eof _ _ _ _⟩
  | cons g gs ih =>
    obtain ⟨a,b⟩ := g
    obtain ⟨ans,h⟩ := total a b l z
    rw [step,h,bind_ok]
    cases ans with
    | none => exact ih _
    | some p => cases p; exact ⟨_,_,rfl⟩

theorem failure (run : allocate ops ([],gs) t l z = ok (none,c)) :
    Miss l z gs ∧ maxId < t.val + z.val ∧ gaps c = gs := by
  rcases exact_result _ _ _ _ _ _ _ run with ⟨miss,eq,out⟩ |
    ⟨_,_,_,_,_,_,_,_,_,_,eq,_⟩
  · have spec := U64.checked_add_bv_spec t z
    cases h : U64.checked_add t z with
    | none =>
      rw [h,U64.max_eq] at spec
      exact ⟨miss,spec,by simpa using out⟩
    | some n => simp [h] at eq
  · contradiction


/-- A restart can select any permitted candidate after a partial reservation
    write, even when the full write never returned successfully. -/
theorem recover_cut (maintained : Maintained depth name codec s image)
    (walk : Free codec s image (fun i => ¬ occupied live i))
    (sorted : ordered t 0#u64 live)
    (scanResult : scan (boundaries t 0#u64 live) 4096 = ok (gs.map natural))
    (endPos : t.val = image.durable.length)
    (run : allocate ops ([],gs) t l z = ok (some (x,u),c))
    (p : DiskPage) (len : z.val = (frame codec p).length) (cut : Nat)
    (restart : Restart s kind disk next) (suffix : Bytes) :
    Recent next.visible s.confirmed ∧
      (load codec (splice image.durable x.val ((frame codec p).take cut) ++ suffix)
        (image.roots next.visible.number)).map View.contents = some next.visible.view.contents := by
  have safe := reclaimed sorted scanResult
  rcases (reservation sorted safe run).2.1 with ⟨rfl,_⟩ | ⟨_,_,fits⟩
  · rw [endPos]
    simp only [splice,List.take_length,List.drop_eq_nil_of_le (Nat.le_add_right _ _),
      List.append_nil,List.append_assoc]
    exact (recover_maintained maintained restart _).2
  · have free := (cut_safe maintained.invariant.2 walk sorted safe endPos run p len cut).1
    rw [len] at free fits
    exact recover_splice maintained _ cut p (by omega) free restart suffix

end PersistCollectionsProofKernel.Maintenance.Allocator
