import Repeated

namespace PersistCollectionsProofKernel.Maintenance.Allocator
open Aeneas Aeneas.Std Result
open PersistCollections PersistCollections.BPlusTree PersistCollections.BPlusTree.Cow
open PersistCollections.BPlusTree.Cow.Physical

/-- The allocator may consume a listed gap or extend the file. -/
def available (t : Word) (gs : List Pair) (i : Nat) :=
  t.val ≤ i ∨ occupied gs i

theorem shrinks (run : allocate ops ([],gs) t l z = ok (some (x,u),c)) :
    (∀ i, available u (gaps c) i → available t gs i) ∧
    (∀ i, containsByte (x.val,x.val + z.val) i → available t gs i) := by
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
      simp only [List.reverse_nil,List.nil_append] at out
      rw [out]
      exact ⟨fun _ h => h.imp_left (fun _ => by omega),fun _ h => .inl h.1⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    subst gs
    refine ⟨?_,fun i hi => .inr ⟨(x,b),by simp,hi.1,Nat.lt_of_lt_of_le hi.2
      (show x.val + z.val ≤ b.val by omega)⟩⟩
    rintro i (tail|⟨g,hg,inside⟩)
    · exact .inl tail
    right
    simp only [out,List.reverse_nil,List.nil_append,List.mem_append] at hg
    rcases hg with (hp|hr)|hp
    · exact ⟨g,by simp [hp],inside⟩
    · unfold rest at hr
      split at hr
      · contradiction
      simp at hr
      subst g
      exact ⟨(x,b),by simp,Nat.le_trans (show x.val ≤ n.val by omega) inside.1,inside.2⟩
    · exact ⟨g,by simp [hp],inside⟩

theorem sources {init : List Pair} (batch : Batch start init t gs used) :
    (∀ i, available t gs i → available start init i) ∧
    (∀ i, reserved used i → available start init i) := by
  induction batch with
  | empty => exact ⟨fun _ h => h,by simp [reserved]⟩
  | push _ run ih =>
    obtain ⟨sub,fresh⟩ := shrinks run
    refine ⟨fun i h => ih.1 i (sub i h),?_⟩
    rintro i ⟨r,hr,inside⟩
    rcases List.mem_cons.mp hr with rfl|old
    · exact ih.1 i (fresh i inside)
    · exact ih.2 i ⟨r,old,inside⟩

theorem consumed (inv : StateOK [] t gs used) (i : Nat)
    (free : available t gs i) : ¬ reserved used i := by
  rintro ⟨r,hr,inside⟩
  have pos := positive inside hr
  have bound := inv.budget i
  rcases free with tail|⟨g,hg,hit⟩
  · split at bound <;> omega
  · have pos' := positive hit (List.mem_map_of_mem (f := natural) hg)
    split at bound <;> omega

/-- Re-establish the actual frame witnesses after a possibly torn write. -/
theorem transport {before after : Bytes} {area : Nat → Prop} (same : ∀ i, ¬ area i → before[i]? = after[i]?)
    (cov : Covers codec before area d link) : Covers codec after area d link := by
  induction d generalizing link with
  | zero => trivial
  | succ d ih =>
    obtain ⟨p,fits,bytes,outside,children⟩ := cov
    refine ⟨p,fits,?_,outside,?_⟩
    · apply Eq.trans _ bytes
      apply List.ext_getElem?
      intro i
      by_cases h : i < (frame codec p).length
      · rw [List.getElem?_take_of_lt h,List.getElem?_take_of_lt h,
          List.getElem?_drop,List.getElem?_drop]
        exact (same _ (outside i h)).symm
      · simp [h]
    · cases p with
      | leaf => trivial
      | branch links => exact fun l hl => ih (children l hl)

structure Ready (depth : Nat) (name : String) (codec : Codec)
    (s : History) (img : Image) (t : Word) (gs : List Pair) : Prop where
  history : Maintained depth name codec s img
  eof : img.durable.length = t.val
  space : StateOK [] t gs []
  free : Free codec s img (available t gs)

theorem extend_batch {init : List Pair} (inv : StateOK [] start init [])
    (batch : Batch start init t gs used) : StateOK [] t gs used := by
  induction batch with
  | empty => exact inv
  | push _ run ih => exact preserve ih run

theorem reset_budget (inv : StateOK live t gs used) : StateOK [] t gs [] := by
  refine ⟨by simp [ordered],?_,by simp,?_⟩
  · intro g hg
    exact ⟨(inv.safe g hg).1,by simp [occupied]⟩
  · intro i
    simp only [hits,Nat.add_zero]
    exact Nat.le_trans (Nat.le_add_right _ _) (inv.budget i)

theorem protect {init : List Pair} (ok : Ready depth name codec s img start init)
    (batch : Batch start init t gs used) : Free codec s img (reserved used) := by
  intro v hv m link hl
  exact covers_subset (sources batch).2 _ _ (ok.free v hv link hl)

theorem overwrite {init : List Pair} (ok : Ready depth name codec s img start init)
    (batch : Batch start init t gs used)
    (writes : Torn (reserved used) img.durable after) :
    Ready depth name codec s {img with durable := after} start init := by
  refine ⟨ok.history.overwrite (protect ok batch) writes,writes.length.trans ok.eof,
    ok.space,?_⟩
  intro v hv m link hl
  apply transport _ (ok.free v hv link hl)
  intro i outside
  simp only [List.getElem?_take]
  rw [writes.outside i (fun hit => outside ((sources batch).2 i hit))]

/-- Each reachable frame is shared from an old candidate or is exactly one
    of this writer's reservations. No condition on the residual gaps. -/
def Origins (codec : Codec) (s : History) (img : Image) (used : List Span)
    (file : Bytes) (link : Option Link) : Prop :=
  ∃ pages, Walk codec file link.toList pages ∧
    ∀ g ∈ pages, natural g ∈ used ∨
      (∀ i, containsByte (natural g) i → ¬ singletonFree codec s img i)
where
  singletonFree (codec : Codec) (s : History) (img : Image) (i : Nat) :=
    Free codec s img (fun j => j = i)

theorem published {init : List Pair} (ok : Ready depth name codec s img start init)
    (batch : Batch start init t gs used)
    (writes : Torn (reserved used) img.durable after)
    (op : Operation depth name s (s.afterRename txn v))
    (written : WrittenTree codec after v.tree file link)
    (size : file.length = t.val)
    (origin : Origins codec s img used file link) :
    Ready depth name codec (s.afterRename txn v) (publish s img v file link) t gs := by
  have prior := overwrite ok batch writes
  have w : WrittenTree codec (after ++ []) v.tree file link := by simpa
  have inv := extend_batch ok.space batch
  refine ⟨prior.history.rename op w,size,reset_budget inv,?_⟩
  intro candidate member
  change candidate ∈ s.candidates ++ [⟨s.nextGeneration,v⟩] at member
  rcases List.mem_append.mp member with old|fresh
  · have valid := (ok.history.invariant.1.preserves (empty_invariant _ _)).1.1
    have ne := Nat.ne_of_lt (valid.2 candidate old).2.1
    obtain ⟨bound,_⟩ := prior.history.invariant.2 candidate old
    change (img.roots candidate.number).endPos ≤ after.length at bound
    obtain ⟨⟨suffix,layout⟩,_⟩ := written.spec
    simp only [publish,↓reduceIte,ne,layout,List.take_append_of_le_length bound]
    intro l hl
    exact covers_subset (sources batch).1 _ _ (prior.free candidate old l hl)
  · have eq := List.mem_singleton.mp fresh
    subst candidate
    obtain ⟨pages,walk,source⟩ := origin
    simp only [publish,ite_true,physicalRoot,List.take_length]
    intro l hl
    apply covers_subset _ _ _ (Walk.covers walk l (by simpa using hl) (l.2+1))
    rintro i free ⟨g,hg,inside⟩
    rcases source g hg with new|shared
    · exact consumed inv i free ⟨_,new,inside⟩
    · apply shared i inside
      intro a ha m k hk
      exact covers_subset (fun j hj => by change j = i at hj; subst j; exact (sources batch).1 i free)
        _ _ (ok.free a ha k hk)

theorem rescan {gs : List Pair} (history : Maintained depth name codec s img)
    (size : img.durable.length = t.val)
    (walks : CandidateWalks codec img s live)
    (sorted : ordered t 0#u64 live)
    (scanResult : scan (boundaries t 0#u64 live) 4096 = ok (gs.map natural)) :
    Ready depth name codec s img t gs := by
  have state := initial_state sorted scanResult
  refine ⟨history,size,reset_budget state,?_⟩
  intro v hv m link hl
  apply covers_subset _ _ _ (candidates_free walks v hv link hl)
  rintro i (tail|⟨g,hg,inside⟩)
  · exact fun hit => Nat.not_le.mpr (before_end sorted hit) tail
  · exact (state.safe g hg).2 i inside

/-- Free-list evolution on the current file. A scan replaces the list;
    publication carries the actual remaining list, without another scan. -/
inductive Updates (depth : Nat) (name : String) (codec : Codec) :
    History → Image → Word → List Pair → Prop where
  | empty : Updates depth name codec (initial name) (genesis name) 0#u64 []
  | commit (prev : Updates depth name codec s img start init)
      (batch : Batch start init t gs used)
      (writes : Torn (reserved used) img.durable after)
      (op : Operation depth name s (s.afterRename txn v))
      (written : WrittenTree codec after v.tree file link)
      (size : file.length = t.val)
      (origin : Origins codec s img used file link) :
      Updates depth name codec (s.afterRename txn v) (publish s img v file link) t gs
  | interrupted (prev : Updates depth name codec s img start init)
      (batch : Batch start init t gs used)
      (writes : Torn (reserved used) img.durable after) :
      Updates depth name codec s {img with durable := after} start init
  | reclaim (prev : Updates depth name codec s img t old)
      (walks : CandidateWalks codec img s live)
      (sorted : ordered t 0#u64 live)
      (scanResult : scan (boundaries t 0#u64 live) 4096 = ok (gs.map natural)) :
      Updates depth name codec s img t gs
  | confirm (prev : Updates depth name codec s img t gs) :
      Updates depth name codec s.afterConfirm img t gs
  | restart (prev : Updates depth name codec s img t gs)
      (crash : Restart s kind disk next) : Updates depth name codec next img t gs

theorem Updates.ready (trace : Updates depth name codec s img t gs) :
    Ready depth name codec s img t gs := by
  induction trace with
  | empty =>
    refine ⟨.start .initialStore,rfl,?_,?_⟩
    · exact ⟨by simp [ordered],by simp [Safe],by simp,by simp [hits]⟩
    · simp [Free,genesis,emptyManifest]
  | commit _ batch writes op written size origin ih =>
    exact published ih batch writes op written size origin
  | interrupted _ batch writes ih => exact overwrite ih batch writes
  | reclaim _ walks sorted scanResult ih =>
    exact rescan ih.history ih.eof walks sorted scanResult
  | confirm _ ih =>
    refine ⟨ih.history.confirm,ih.eof,ih.space,?_⟩
    intro v hv
    simp only [History.candidates,History.afterConfirm,List.mem_singleton] at hv
    subst v
    exact ih.free _ (ih.history.invariant.1.preserves (empty_invariant _ _)).1.1.1
  | restart _ crash ih =>
    refine ⟨ih.history.restart crash,ih.eof,ih.space,?_⟩
    cases crash <;> exact ih.free

/-- After any number of publications and reclaims, the next extracted
    batch avoids every candidate, and its own reservations are disjoint. -/
theorem next_batch (trace : Updates depth name codec s img start init)
    (batch : Batch start init t gs used) :
    Free codec s img (reserved used) ∧ used.Pairwise Separate ∧
    (∀ i, available t gs i → ¬ reserved used i) := by
  have inv := extend_batch trace.ready.space batch
  refine ⟨protect trace.ready batch, pairwise (fun i => ?_),consumed inv⟩
  have bound := inv.budget i
  split at bound <;> omega

/-- Recovery after any partial batch, including orphan bytes past EOF.
    No successful write or new-root provenance is required for this cut. -/
theorem recover_updates (trace : Updates depth name codec s img start init)
    (batch : Batch start init t gs used)
    (writes : Torn (reserved used) img.durable after)
    (restart : Restart s kind disk next) (suffix : Bytes) :
    Recent next.visible s.confirmed ∧
      (load codec (after ++ suffix) (img.roots next.visible.number)).map View.contents =
        some next.visible.view.contents :=
  (recover_maintained (overwrite trace.ready batch writes).history restart suffix).2

end PersistCollectionsProofKernel.Maintenance.Allocator
