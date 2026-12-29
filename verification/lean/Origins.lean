import Updates

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation
open Aeneas Aeneas.Std Result
open PersistCollections PersistCollections.BPlusTree PersistCollections.BPlusTree.Cow
open PersistCollections.BPlusTree.Cow.Physical

structure Context where
  codec : Codec
  history : History
  img : Image
  old : Bytes
  file : Bytes
  used : List Span

def Shared (ctx : Context) (l : Link) :=
  ∃ d tree, read ctx.codec ctx.old d l = some tree ∧
    ∀ area, Free ctx.codec ctx.history ctx.img area → Covers ctx.codec ctx.old area d l

variable {ctx : Context} {v : Generation} {l c : Link}
theorem root_shared (backed : Backed ctx.codec ctx.history ctx.img)
    (hv : v ∈ ctx.history.candidates)
    (old : ctx.old = ctx.img.durable.take (ctx.img.roots v.number).endPos)
    (root : (ctx.img.roots v.number).tree = some l) : Shared ctx l := by
  have h := (backed v hv).2 []
  simp only [List.append_nil,load,root,reopenTree] at h
  split at h
  next =>
    rw [← old] at h
    cases eq : read ctx.codec ctx.old (l.2 + 1) l with
    | none => simp [eq] at h
    | some p =>
      refine ⟨_,_,eq,fun area free => ?_⟩
      rw [old]
      exact free v hv l (by simp [root])
  next => contradiction

theorem child_shared (parent : Shared ctx l)
    (decoded : readFrame ctx.codec ctx.old l.2 = some (.branch cs))
    (hc : c ∈ cs) : Shared ctx c := by
  obtain ⟨d,tree,ok,cover⟩ := parent
  cases d with
  | zero => contradiction
  | succ d =>
    let f := fun child : Link => (read ctx.codec ctx.old d child).map (child.1, ·)
    have done : ∃ ys, cs.mapM f = some ys := by
      rw [Physical.read,decoded] at ok
      simp only [Bind.bind,Option.bind] at ok
      split at ok
      · change (cs.mapM f).map Page.branch = some tree at ok
        cases h : cs.mapM f with
        | none => simp [h] at ok
        | some ys => exact ⟨_,rfl⟩
      · contradiction
    obtain ⟨y,hy⟩ := mapM_success_at f cs c hc done
    unfold f at hy
    cases h : read ctx.codec ctx.old d c with
    | none => simp [h] at hy
    | some p =>
      refine ⟨_,_,h,fun area free => ?_⟩
      obtain ⟨q,fit,bytes,_,children⟩ := cover area free
      rw [frame_at _ _ _ _ fit bytes] at decoded
      cases decoded
      exact children c hc

def span (ctx : Context) (l : Link) (p : DiskPage) : Span :=
  (l.2,l.2 + (frame ctx.codec p).length)

/-- Write callback contract in the final file. -/
structure Emitted (ctx : Context) (p : DiskPage) (l : Link) : Prop where
  allocated : span ctx l p ∈ ctx.used
  stored : PageRead.Stored ctx.codec ctx.file l.2 p
  first : acceptable l.1 p = true

inductive Known (ctx : Context) : Link → Prop where
  | shared {l : Link} (h : Shared ctx l) : Known ctx l
  | written {l : Link} (out : Emitted ctx p l)
      (children : ∀ c ∈ linksOf p, Known ctx c) : Known ctx l

structure Stable (ctx : Context) : Prop where
  freeArea : Free ctx.codec ctx.history ctx.img (reserved ctx.used)
  unchanged : ∀ i < ctx.old.length, ¬ reserved ctx.used i → ctx.old[i]? = ctx.file[i]?

theorem old_step (stable : Stable ctx) (shared : Shared ctx l) :
    ∃ p, readFrame ctx.codec ctx.file l.2 = some p ∧
      (∀ i, containsByte (span ctx l p) i → ¬ Origins.singletonFree ctx.codec ctx.history ctx.img i) ∧
      (∀ child ∈ linksOf p, Known ctx child) := by
  obtain ⟨d,tree,ok,cover⟩ := shared
  cases d with
  | zero => contradiction
  | succ d =>
    obtain ⟨p,fit,bytes,outside,_⟩ := cover _ stable.freeArea
    have oldRead := frame_at _ _ _ _ fit bytes
    have bound := PageRead.Stored.bound (show PageRead.Stored ctx.codec ctx.old l.2 p from ⟨fit,bytes⟩)
    refine ⟨p,frame_at _ _ _ _ fit ?_,?_,?_⟩
    · apply Eq.trans _ bytes
      apply List.ext_getElem?
      intro i
      by_cases h : i < (frame ctx.codec p).length
      · rw [List.getElem?_take_of_lt h,List.getElem?_take_of_lt h,
          List.getElem?_drop,List.getElem?_drop]
        exact (stable.unchanged _ (by omega) (outside i h)).symm
      · simp [h]
    · intro i hit free
      obtain ⟨q,qfit,qbytes,miss,_⟩ := cover _ free
      rw [frame_at _ _ _ _ qfit qbytes] at oldRead
      cases oldRead
      simp only [containsByte,span] at hit
      exact miss (i-l.2) (by omega) (by omega)
    · cases p with
      | leaf => simp [linksOf]
      | branch cs =>
        exact fun child hc => .shared (child_shared ⟨_,_,ok,cover⟩ oldRead hc)

def From (ctx : Context) (g : Pair) :=
  natural g ∈ ctx.used ∨
  ∀ i, containsByte (natural g) i → ¬ Origins.singletonFree ctx.codec ctx.history ctx.img i

theorem known_step (stable : Stable ctx) (k : Known ctx l)
    (dec : Decoded ctx.codec ctx.file l p g) :
    From ctx g ∧ ∀ child ∈ linksOf p, Known ctx child := by
  have decoded := frame_at _ _ _ _ dec.fits dec.bytes
  have eq : natural g = span ctx l p := Prod.ext dec.ends.1 dec.ends.2.1
  unfold From
  rw [eq]
  cases k with
  | shared h =>
    obtain ⟨q,r,old,children⟩ := old_step stable h
    rw [decoded] at r
    cases r
    exact ⟨.inr old,children⟩
  | written out children =>
    rw [frame_at _ _ _ _ out.stored.fits out.stored.bytes] at decoded
    cases decoded
    exact ⟨.inl out.allocated,children⟩

theorem walk_from (stable : Stable ctx) (walk : Walk ctx.codec ctx.file roots pages)
    (known : ∀ l ∈ roots, Known ctx l) : ∀ g ∈ pages, From ctx g := by
  induction walk with
  | done => simp
  | visit dec schedule _ _ inserted ih =>
    obtain ⟨head,children⟩ := known_step stable (known _ (by simp)) dec
    intro g hg
    rcases (inserted g).mp hg with rfl|later
    · exact head
    · apply ih _ _ later
      rw [schedule.exact]
      intro child hc
      rcases List.mem_append.mp hc with h|h
      · exact children _ h
      · exact known _ (List.mem_cons_of_mem _ h)

/-- `split_off` partitions existing entries, including the replacement child. -/
theorem chunk_member {xs ys : List α} (h : ys ∈ chunks edit xs) (mem : x ∈ ys) :
    x ∈ xs := by
  unfold chunks at h
  split at h
  · contradiction
  cases edit with
  | delete => simp at h; subst ys; exact mem
  | insert =>
    by_cases big : fanout < xs.length
    · simp [big] at h
      rcases h with rfl|rfl
      · exact List.mem_of_mem_take mem
      · exact List.mem_of_mem_drop mem
    · simp [big] at h; subst ys; exact mem

inductive Writes (ctx : Context) : List DiskPage → List Link → Prop where
  | nil : Writes ctx [] []
  | cons {l : Link} (out : Emitted ctx p l) (tail : Writes ctx ps ls) :
      Writes ctx (p::ps) (l::ls)

def AllKnown (ctx : Context) (ls : List Link) := ∀ x ∈ ls, Known ctx x

theorem Writes.known (writes : Writes ctx ps ls)
    (edges : ∀ p ∈ ps, AllKnown ctx (linksOf p)) : AllKnown ctx ls := by
  induction writes with
  | nil => simp [AllKnown]
  | cons out _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|mem
    · exact .written out (edges _ (by simp))
    · exact ih (fun p h => edges p (List.mem_cons_of_mem _ h)) _ mem

theorem split_exact (n : Std.Usize) :
    (do let m ← insert_split n; ok (m.map (fun x => x.val))) =
      ok (if fanout < n.val then some (n.val / 2) else none) := by
  unfold insert_split FANOUT
  split
  next h =>
    change 16 < n.val at h
    simp only [fanout,h,↓reduceIte]
    have eq : n / 2#usize = UScalar.div n 2#usize := rfl
    rw [eq,UScalar.div,ite_eq_left_iff.mpr (fun h => False.elim (h (by decide))),bind_ok,bind_ok]
    rfl
  next h =>
    change ¬ 16 < n.val at h
    simp [fanout,h]

-- The geometric split invariant is independent of the chosen page width.
theorem splitCapacity (xs : List α) (width : Nat) (positive : 0 < width)
    (overflow : xs.length = width + 1) :
    let mid := xs.length / 2
    xs.take mid ++ xs.drop mid = xs ∧
    0 < (xs.take mid).length ∧ (xs.take mid).length ≤ width ∧
    0 < (xs.drop mid).length ∧ (xs.drop mid).length ≤ width := by
  dsimp only
  refine ⟨List.take_append_drop _ _,?_⟩
  rw [List.length_take,List.length_drop]
  omega

theorem productionSplit (xs : List α) (n : Std.Usize) (len : n.val = xs.length)
    (overflow : xs.length = fanout + 1) :
    ∃ mid, insert_split n = ok (some mid) ∧
      xs.take mid.val ++ xs.drop mid.val = xs ∧
      0 < (xs.take mid.val).length ∧ (xs.take mid.val).length ≤ fanout ∧
      0 < (xs.drop mid.val).length ∧ (xs.drop mid.val).length ≤ fanout := by
  have h := split_exact n
  have big : fanout < n.val := by omega
  rw [ite_eq_left big] at h
  cases e : insert_split n with
  | ret m =>
    rw [e] at h
    cases m with
    | none => simp at h
    | some mid =>
      simp at h
      refine ⟨mid,rfl,?_⟩
      rw [h,len]
      exact splitCapacity xs fanout (by decide) overflow
  | _ => rw [e] at h; simp at h

theorem promote_exact (root : Bool) (n : Std.Usize) :
    promote_child root n = ok (root && decide (n.val = 1)) := by
  cases root <;> simp [promote_child]
  scalar_tac

theorem rust_chunks (xs : List α) (n : Std.Usize) (len : n.val = xs.length)
    (nonempty : xs ≠ []) (row : Row) :
    (do let m ← insert_split n
        ok (match m with
          | none => [xs]
          | some mid => [xs.take mid.val,xs.drop mid.val])) =
      ok (chunks (.insert row) xs) := by
  have h := split_exact n
  let divide := fun m : Option Nat => match m with
    | none => [xs]
    | some mid => [xs.take mid,xs.drop mid]
  have mapEq := congrArg (fun r => Std.bind r (fun x => ok (divide x))) h
  simp [divide,len] at mapEq
  unfold chunks
  simp only [List.isEmpty_iff,nonempty,↓reduceIte]
  have lhs : (fun m : Option Std.Usize => ok (match m with | none => [xs] | some mid => [xs.take mid.val,xs.drop mid.val])) =
      (fun m => ok (divide (m.map (fun x => x.val)))) := by funext m; cases m <;> rfl
  rw [lhs]
  by_cases big : fanout < xs.length <;> simpa [divide,big] using mapEq

/-- Relate the Rust split decision to the links actually passed to write. -/
inductive Pieces {α : Type} : Edit → List α → List (List α) → Prop where
  | insert (n : Std.Usize) (len : n.val = xs.length) (nonempty : xs ≠ [])
      (run : (do let m ← insert_split n
                 ok (match m with
                   | none => [xs]
                   | some mid => [xs.take mid.val,xs.drop mid.val])) = ok parts) :
      Pieces (.insert row) xs parts
  | delete : Pieces (.delete key) xs (chunks (.delete key) xs)

theorem Pieces.exact (h : Pieces edit xs parts) : parts = chunks edit xs := by
  cases h with
  | insert n len nonempty run =>
    rw [rust_chunks _ _ len nonempty _] at run
    exact (Result.ok_injective run).symm
  | delete => rfl

/-- Physical link edits. The selected slot is arbitrary: provenance does
    not depend on choosing the correct predecessor for the search key. -/
inductive Rewrite (ctx : Context) (edit : Edit) : Bool → Link → List Link → Prop where
  | leaf {l : Link} (readOld : readFrame ctx.codec ctx.old l.2 = some (.leaf rows))
      (change : editRows edit rows = some updated)
      (pieces : Pieces edit updated parts)
      (emit : Writes ctx (parts.map DiskPage.leaf) out) :
      Rewrite ctx edit root l out
  | branch {l : Link} (readOld : readFrame ctx.codec ctx.old l.2 =
        some (.branch (pre ++ child::post)))
      (sub : Rewrite ctx edit false child replacement)
      (pieces : Pieces edit (pre ++ replacement ++ post) parts)
      (emit : Writes ctx (parts.map DiskPage.branch) out) :
      Rewrite ctx edit root l out
  | collapse {l : Link} (deleting : edit = .delete key)
      (readOld : readFrame ctx.codec ctx.old l.2 = some (.branch (pre ++ child::post)))
      (sub : Rewrite ctx edit false child replacement)
      (n : Std.Usize) (len : n.val = (pre ++ replacement ++ post).length)
      (promote : promote_child true n = ok true)
      (head : (pre ++ replacement ++ post).head? = some sole) :
      Rewrite ctx edit true l [sole]

theorem splice_known {pre post : List Link} (parent : Shared ctx l)
    (readOld : readFrame ctx.codec ctx.old l.2 = some (.branch (pre ++ child::post)))
    (ih : Shared ctx child → AllKnown ctx replacement) :
    AllKnown ctx (pre ++ replacement ++ post) := by
  have fresh := ih (child_shared parent readOld (by simp))
  intro x hx
  simp only [List.mem_append] at hx
  rcases hx with (h|h)|h
  · exact .shared (child_shared parent readOld (by simp [h]))
  · exact fresh x h
  · exact .shared (child_shared parent readOld (by simp [h]))

theorem Rewrite.known (run : Rewrite ctx edit root l out) (parent : Shared ctx l) :
    AllKnown ctx out := by
  induction run with
  | leaf _ _ _ emit =>
    apply emit.known
    intro p hp
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp
    simp [linksOf,AllKnown]
  | branch readOld _ pieces emit ih =>
    rw [pieces.exact] at emit
    have all := splice_known parent readOld ih
    apply emit.known
    intro p hp
    obtain ⟨cs,mem,rfl⟩ := List.mem_map.mp hp
    exact fun x hx => all x (chunk_member mem hx)
  | collapse _ readOld _ n len promote head ih =>
    have all := splice_known parent readOld ih
    rw [promote_exact] at promote
    have one := Result.ok_injective promote
    simp only [Bool.true_and,decide_eq_true_eq,len] at one
    obtain ⟨a,eq⟩ := List.length_eq_one_iff.mp one
    rw [eq] at head all
    simp at head
    subst a
    exact all

/-- Successful publication paths. Missing keys return before publication. -/
inductive Change (ctx : Context) : Edit → Option Link → Option Link → Prop where
  | create {l : Link} (out : Emitted ctx (.leaf [row]) l) :
      Change ctx (.insert row) none (some l)
  | replace {l : Link} (run : Rewrite ctx edit true l [nextLink]) :
      Change ctx edit (some l) (some nextLink)
  | split {l : Link} (run : Rewrite ctx (.insert row) true l [a,b])
      (out : Emitted ctx (.branch [a,b]) top) :
      Change ctx (.insert row) (some l) (some top)
  | clear {l : Link} (run : Rewrite ctx (.delete key) true l []) :
      Change ctx (.delete key) (some l) none

theorem Change.known (change : Change ctx edit root nextRoot)
    (old : ∀ x ∈ root, Shared ctx x) : AllKnown ctx nextRoot.toList := by
  cases change with
  | create out =>
    intro x hx
    simp at hx
    subst x
    exact .written out (by simp [linksOf])
  | replace run => exact run.known (old _ rfl)
  | split run out =>
    intro x hx
    simp at hx
    subst x
    exact .written out (run.known (old _ rfl))
  | clear => simp [AllKnown]

theorem derive (stable : Stable ctx) (backed : Backed ctx.codec ctx.history ctx.img)
    (hv : v ∈ ctx.history.candidates)
    (old : ctx.old = ctx.img.durable.take (ctx.img.roots v.number).endPos)
    (change : Change ctx edit (ctx.img.roots v.number).tree nextRoot)
    (walk : Walk ctx.codec ctx.file nextRoot.toList pages) :
    Origins ctx.codec ctx.history ctx.img ctx.used ctx.file nextRoot := by
  have known := change.known (fun _ h => root_shared backed hv old h)
  exact ⟨pages,walk,walk_from stable walk known⟩

/-- A successful page placement supplies the byte witness. Later writes
    need preserve only this reservation, not the rest of the file. -/
theorem emitted_of_place (saved : PageWrite.place ctx.codec prior offset first p = some (out,l))
    (allocated : span ctx l p ∈ ctx.used)
    (keep : ∀ i, containsByte (span ctx l p) i → out[i]? = ctx.file[i]?) :
    Emitted ctx p l := by
  obtain ⟨_,link,written⟩ := PageWrite.place_spec _ _ _ _ _ saved
  subst l
  have raw := PageWrite.placed_frame _ _ _ _ _ saved
  refine ⟨allocated,⟨raw.fits,?_⟩,?_⟩
  · apply Eq.trans _ raw.bytes
    apply List.ext_getElem?
    intro i
    by_cases h : i < (frame ctx.codec p).length
    · rw [List.getElem?_take_of_lt h,List.getElem?_take_of_lt h,
        List.getElem?_drop,List.getElem?_drop]
      exact (keep _ (by simp [containsByte,span,h])).symm
    · simp [h]
  · unfold writePage at written
    split at written
    next checks =>
      simp only [Bool.and_eq_true] at checks
      exact checks.1.1.1
    next => contradiction

def context (codec : Codec) (s : History) (img : Image) (file : Bytes) (used : List Span) :
    Context := ⟨codec,s,img,img.durable.take (img.roots s.visible.number).endPos,file,used⟩

/-- Replace the Origins premise of Updates.commit with a physical edit
    and a successful enumeration of its output. -/
theorem commit_edit (prev : Updates depth name codec s img start init)
    (batch : Batch start init t gs used)
    (writes : Torn (reserved used) img.durable after)
    (op : Operation depth name s (s.afterRename txn view))
    (written : WrittenTree codec after view.tree file link)
    (size : file.length = t.val)
    (change : Change (context codec s img file used) edit (img.roots s.visible.number).tree link)
    (walk : Walk codec file link.toList pages) :
    Updates depth name codec (s.afterRename txn view) (publish s img view file link) t gs := by
  have hist := prev.ready.history.invariant
  have visible := (hist.1.preserves (empty_invariant _ _)).1.1.1
  have stable : Stable (context codec s img file used) := by
    refine ⟨(next_batch prev batch).1,?_⟩
    intro i hi outside
    obtain ⟨⟨suffix,layout⟩,_⟩ := written.spec
    simp only [context,List.length_take] at hi
    simp only [context,layout]
    rw [List.getElem?_take_of_lt (by omega),List.getElem?_append_left (by rw [writes.length]; omega)]
    exact writes.outside i outside
  exact .commit prev batch writes op written size (derive stable hist.2 visible rfl change walk)

/-- The batch is newest first. Later page writes cannot invalidate
    an earlier placement, even if they reuse holes below its address. -/
theorem emitted_from_batch (saved : PageWrite.place ctx.codec prior offset first p = some (out,l))
    (log : ctx.used = later ++ span ctx l p :: earlier)
    (disjoint : ctx.used.Pairwise Separate)
    (effects : ∀ i < out.length, ¬ reserved later i → out[i]? = ctx.file[i]?) :
    Emitted ctx p l := by
  apply emitted_of_place saved (by rw [log]; simp)
  intro i inside
  have bound := (PageWrite.placed_frame _ _ _ _ _ saved).bound
  have link := (PageWrite.place_spec _ _ _ _ _ saved).2.1
  apply effects i
  · simp only [containsByte,span,link] at inside
    omega
  · rintro ⟨g,hg,hit⟩
    rw [log] at disjoint
    exact (List.pairwise_append.mp disjoint).2.2 g hg _ (by simp) i hit inside

/-- Each byte of a fresh frame is free relative to every prior candidate.
    Thus a nonempty frame cannot also be inherited. -/
theorem fresh_bytes (stable : Stable ctx) (out : Emitted ctx p l)
    (inside : containsByte (span ctx l p) i) :
    Origins.singletonFree ctx.codec ctx.history ctx.img i := by
  intro v hv m k hk
  apply covers_subset _ _ _ (stable.freeArea v hv k hk)
  intro j hj
  change j = i at hj
  subst j
  exact ⟨_,out.allocated,inside⟩

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation
