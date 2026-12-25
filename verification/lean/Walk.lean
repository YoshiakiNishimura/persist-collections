import Maintenance

namespace PersistCollectionsProofKernel.Maintenance
open Aeneas Aeneas.Std Result WP
open PersistCollections PersistCollections.BPlusTree PersistCollections.BPlusTree.Cow
open PersistCollections.BPlusTree.Cow.Physical

theorem queue_exact {T : Type} (inst : core.marker.Copy T)
    (stack : alloc.vec.Vec T) (children : Slice T) (count : Std.Usize)
    (bound : count.val ≤ children.val.length)
    (space : stack.val.length + count.val ≤ Usize.max) :
    queue_children inst stack children count ⦃ out =>
      out.val = stack.val ++ (children.val.take count.val).reverse ⦄ := by
  generalize eq : count.val = n at *
  induction n generalizing count stack with
  | zero =>
    rw [queue_children]
    have h : count = 0#usize := by scalar_tac
    simp [h]
  | succ n ih =>
    rw [queue_children]
    have h : count ≠ 0#usize := by scalar_tac
    simp only [bne_iff_ne]
    split
    case isFalse bad => contradiction
    apply spec_bind (Usize.sub_spec (x := count) (y := 1#usize) (by change 1 ≤ _; omega))
    intro last sub
    have val : last.val = n := by
      have h' : last.val = count.val - 1 := sub.1
      omega
    apply spec_bind (Slice.index_usize_spec children last (by change _ < children.val.length; omega))
    intro child get
    apply spec_bind (alloc.vec.Vec.push_spec stack child (by omega))
    intro next pushed
    apply spec_mono (ih next last val (by omega) (by rw [pushed, List.length_append]; simp; omega))
    intro out result
    rw [result, pushed, get, List.take_add_one, List.getElem?_eq_getElem (by omega : n < children.val.length)]
    rw [List.reverse_append]
    simp [val]

def linksOf : DiskPage → List Link
  | .leaf _ => []
  | .branch xs => xs

/-- Stack lists are top-first, Vec storage is bottom-first. The read adapter
    presents a Link as its two u64 fields. -/
inductive Scheduled (rest : List Link) : DiskPage → List Link → Prop where
  | leaf (rows) : Scheduled rest (.leaf rows) rest
  | branch (inst : core.marker.Copy Pair) (stack : alloc.vec.Vec Pair)
      (children : Slice Pair) (n : Std.Usize)
      (full : n.val = children.val.length)
      (space : stack.val.length + n.val ≤ Usize.max)
      (input : stack.val.reverse.map natural = rest)
      (run : queue_children inst stack children n ⦃ out =>
        out.val.reverse.map natural = nextStack ⦄) :
      Scheduled rest (.branch (children.val.map natural)) nextStack

theorem Scheduled.exact (step : Scheduled rest page nextStack) :
    nextStack = linksOf page ++ rest := by
  cases step with
  | leaf => rfl
  | branch inst stack children n full space input run =>
    obtain ⟨out, value, result⟩ := spec_exists (spec_and
      (queue_exact inst stack children n full.le space) run)
    rw [← result, value, full]
    simp [linksOf, input]

theorem live_frame_exact (a b limit : Word) :
    observe (live_frame a b limit) =
      ok (if a.val < b.val ∧ b.val ≤ limit.val then some (a.val,b.val) else none) := by
  unfold live_frame
  change observe (if a.val < b.val then
    if b.val ≤ limit.val then ok (some (a,b)) else ok none else ok none) = _
  split <;> simp_all
  split <;> simp_all [natural]

/-- Successful read contract. The stream position includes the length prefix.
    No reachability or free-space premise is assumed here. -/
structure Decoded (codec : Codec) (file : Bytes) (link : Link)
    (page : DiskPage) (g : Pair) : Prop where
  fits : (checked codec page).length ≤ 16777216
  bytes : (file.drop link.2).take (frame codec page).length = frame codec page
  recorded : ∃ a b limit : Word, a.val = link.2 ∧
    b.val = link.2 + (frame codec page).length ∧ limit.val = file.length ∧
    observe (live_frame a b limit) = ok (some (natural g))

theorem Decoded.ends (h : Decoded codec file link page g) :
    g.1.val = link.2 ∧ g.2.val = link.2 + (frame codec page).length ∧
      g.1.val < g.2.val ∧ g.2.val ≤ file.length := by
  obtain ⟨a,b,limit,ha,hb,hl,got⟩ := h.recorded
  rw [live_frame_exact] at got
  have eq := Result.ok_injective got
  split at eq
  next good =>
    simp [natural] at eq
    omega
  next => contradiction

/-- Successful loop traces only. The map is observed extensionally in sorted
    order; a duplicate, failed read or malformed frame never returns a trace. -/
inductive Walk (codec : Codec) (file : Bytes) : List Link → List Pair → Prop where
  | done : Walk codec file [] []
  | visit (read : Decoded codec file link page g)
      (schedule : Scheduled rest page todo)
      (tail : Walk codec file todo later)
      (fresh : ∀ x ∈ later, x.1.val ≠ g.1.val)
      (inserted : ∀ x, x ∈ live ↔ x = g ∨ x ∈ later) :
      Walk codec file (link :: rest) live

/-- Reachability uses only the deterministic decoder, independent of DFS. -/
inductive PathTo (codec : Codec) (file : Bytes) : Link → Nat → Prop where
  | here (link) : PathTo codec file link link.2
  | down (read : readFrame codec file link.2 = some page)
      (edge : child ∈ linksOf page) (path : PathTo codec file child addr) :
      PathTo codec file link addr

theorem Walk.exact (run : Walk codec file roots live) (addr : Nat) :
    (∃ g ∈ live, g.1.val = addr) ↔ ∃ r ∈ roots, PathTo codec file r addr := by
  induction run with
  | done => simp
  | @visit link page g rest todo later live read schedule tail fresh inserted ih =>
    have decoded := frame_at codec file link.2 page read.fits read.bytes
    rw [schedule.exact] at ih
    constructor
    · rintro ⟨x,hx,atX⟩
      rcases (inserted x).mp hx with rfl | old
      · rw [← atX,read.ends.1]
        exact ⟨link,by simp,.here _⟩
      · obtain ⟨r,mem,path⟩ := ih.mp ⟨x,old,atX⟩
        rcases List.mem_append.mp mem with edge | member
        · exact ⟨link,by simp,.down decoded edge path⟩
        · exact ⟨r,List.mem_cons_of_mem _ member,path⟩
    · rintro ⟨r,mem,path⟩
      have lift : (∃ c ∈ linksOf page ++ rest, PathTo codec file c addr) →
          ∃ x ∈ live, x.1.val = addr := by
        intro h
        obtain ⟨x,hx,atX⟩ := ih.mpr h
        exact ⟨x,(inserted x).mpr (.inr hx),atX⟩
      rcases List.mem_cons.mp mem with rfl | member
      · cases path with
        | here => exact ⟨g,(inserted g).mpr (.inl rfl),read.ends.1⟩
        | down found edge path =>
          rw [decoded] at found
          cases found
          exact lift ⟨_,List.mem_append.mpr (.inl edge),path⟩
      · exact lift ⟨r,List.mem_append.mpr (.inr member),path⟩

theorem Walk.covers (run : Walk codec file roots live)
    (r : Link) (member : r ∈ roots) (d : Nat) :
    Covers codec file (fun i => ¬ occupied live i) d r := by
  induction run generalizing d r with
  | done => contradiction
  | @visit link page g rest todo later live read schedule tail fresh inserted ih =>
    have protect (c : Link) (hc : c ∈ linksOf page ++ rest) (k : Nat) :
        Covers codec file (fun i => ¬ occupied live i) k c := by
      apply covers_subset _ k c (ih c (by rw [schedule.exact]; exact hc) k)
      intro i outside hit
      obtain ⟨x,hx,inside⟩ := hit
      exact outside ⟨x,(inserted x).mpr (.inr hx),inside⟩
    rcases List.mem_cons.mp member with rfl | old
    · cases d with
      | zero => trivial
      | succ d =>
        refine ⟨page,read.fits,read.bytes,?_,?_⟩
        · intro i hi outside
          apply outside
          refine ⟨g,(inserted g).mpr (.inl rfl),?_⟩
          unfold containsByte natural
          obtain ⟨start,stop,_⟩ := read.ends
          simp only [start,stop]
          omega
        · cases page with
          | leaf => trivial
          | branch xs => exact fun c hc => protect c (List.mem_append.mpr (.inl hc)) d
    · exact protect r (List.mem_append.mpr (.inr old)) d

theorem Walk.bounds (run : Walk codec file roots live) (x : Pair) (mem : x ∈ live) :
    x.1.val < x.2.val ∧ x.2.val ≤ file.length := by
  induction run with
  | done => contradiction
  | visit read _ _ _ inserted ih =>
    rcases (inserted x).mp mem with rfl | old
    · exact read.ends.2.2
    · exact ih old

/-- The final BTreeMap iteration rejects every overlapping interval. -/
def nonoverlap : Nat → List Pair → Prop
  | _, [] => True
  | cursor, g :: gs => cursor ≤ g.1.val ∧ nonoverlap g.2.val gs

theorem walk_order (live : List Pair) (cursor eof : Word)
    (start : cursor.val ≤ eof.val) (checkedOrder : nonoverlap cursor.val live)
    (bounds : ∀ x ∈ live, x.1.val < x.2.val ∧ x.2.val ≤ eof.val) :
    ordered eof cursor live := by
  induction live generalizing cursor with
  | nil => exact start
  | cons g gs ih =>
    have valid := bounds g (by simp)
    exact ⟨checkedOrder.1,valid.1,ih g.2 valid.2 checkedOrder.2
      (fun x hx => bounds x (List.mem_cons_of_mem _ hx))⟩

def RootWalk (codec : Codec) (image : Image) (v : Generation) (live : List Pair) :=
  let m := image.roots v.number
  Walk codec (image.durable.take m.endPos) m.tree.toList live

/-- Multiple candidates can share frames. Union their walks, without treating a
    shared address as a duplicate within either individual tree. -/
def CandidateWalks (codec : Codec) (image : Image) (s : History) (live : List Pair) :=
  ∀ v ∈ s.candidates, ∃ pages, RootWalk codec image v pages ∧ ∀ g ∈ pages, g ∈ live

theorem candidates_free (walks : CandidateWalks codec image s live) :
    Free codec s image (fun i => ¬ occupied live i) := by
  intro v hv m link hl
  obtain ⟨pages,run,sub⟩ := walks v hv
  unfold RootWalk at run
  apply covers_subset _ _ _ (Walk.covers run link (by simpa [m] using hl) (link.2 + 1))
  intro i miss hit
  obtain ⟨x,hx,inside⟩ := hit
  exact miss ⟨x,sub x hx,inside⟩

theorem synced_walk {s : History} (run : RootWalk codec image s.visible live) :
    CandidateWalks codec image s.afterConfirm live := by
  intro v hv
  have eq : v = s.visible := by simpa [History.candidates, History.afterConfirm] using hv
  subst v
  exact ⟨live,run,fun _ h => h⟩

/-- Every physical address reached from a confirmed or pending manifest is
    present in the union, including descendants below shared branch pages. -/
theorem candidate_complete (walks : CandidateWalks codec image s live)
    (member : v ∈ s.candidates) (root : link ∈ (image.roots v.number).tree)
    (path : PathTo codec (image.durable.take (image.roots v.number).endPos) link addr) :
    ∃ g ∈ live, g.1.val = addr := by
  obtain ⟨pages,run,sub⟩ := walks v member
  unfold RootWalk at run
  obtain ⟨g,hg,eq⟩ := (Walk.exact run addr).mpr ⟨link,by simpa using root,path⟩
  exact ⟨g,sub g hg,eq⟩

/-- The CLI does not scan a lone root until the directory barrier succeeds.
    In the model this is the confirm step. No Free or ordered premise remains. -/
theorem walk_reuse_recovery (run : Maintained depth name codec s image)
    (live gs : List Pair) (eof lo size : Word) (start stop cut : Nat) (page : DiskPage)
    (len : size.val = (frame codec page).length)
    (limit : eof.val = image.durable.length)
    (walk : RootWalk codec image s.visible live)
    (checkedOrder : nonoverlap 0 live)
    (allocated : scan (boundaries eof 0#u64 live) 4096 = ok (gs.map natural))
    (found : firstFit lo size gs = ok (some (start,stop)))
    (restart : Restart s.afterConfirm kind disk next) (tail : Bytes) :
    next.visible = s.visible ∧ Recent next.visible s.confirmed ∧
      (load codec (splice image.durable start ((frame codec page).take cut) ++ tail)
        (image.roots next.visible.number)).map View.contents = some next.visible.view.contents := by
  have same : next.visible = s.visible := by
    cases restart with
    | process => rfl
    | power survivor _ possible _ =>
      simpa [History.afterPower, History.candidates, History.afterConfirm] using possible
  have valid := (run.invariant.1.preserves (empty_invariant _ _)).1.1
  have floor := (valid.2 s.visible valid.1).1
  refine ⟨same, ?_, ?_⟩
  · rw [same]
    exact ⟨floor.1, fun eq => congrArg View.contents (floor.2 eq)⟩
  refine (reclaim_reuse_recovery run.confirm live gs eof lo size start stop cut page len
    limit.le ?_ (candidates_free (synced_walk walk)) allocated found restart tail).2
  apply walk_order live 0#u64 eof (Nat.zero_le _) checkedOrder
  intro x hx
  unfold RootWalk at walk
  obtain ⟨pos,bound⟩ := Walk.bounds walk x hx
  rw [List.length_take] at bound
  exact ⟨pos, Nat.le_trans bound ((Nat.min_le_right _ _).trans limit.ge)⟩

/-- A validated full branch always has a successful scheduling step when
    the stack fits. This does not require a successful trace as input. -/
theorem schedule_total (stack : alloc.vec.Vec Pair) (children : Slice Pair)
    (n : Std.Usize) (full : n.val = children.val.length)
    (space : stack.val.length + n.val ≤ Usize.max) :
    Scheduled (stack.val.reverse.map natural) (.branch (children.val.map natural))
      (children.val.map natural ++ stack.val.reverse.map natural) := by
  let inst : core.marker.Copy Pair := { cloneInst := { clone := fun x => ok x } }
  apply Scheduled.branch inst stack children n full space rfl
  apply spec_mono (queue_exact inst stack children n full.le space)
  intro out value
  rw [value,full]
  simp

/-- Natural-valued termination measure, independent of the number of bytes
    in a page. Rust bounds fanout to 16 and requires backward links. -/
def work : List Link → Nat
  | [] => 0
  | x :: xs => 17 ^ x.2 + work xs

private theorem work_append (xs ys : List Link) :
    work (xs ++ ys) = work xs + work ys := by
  induction xs <;> simp [work, *, Nat.add_assoc]

private theorem child_work (xs : List Link) (n : Nat)
    (below : ∀ c ∈ xs, c.2 ≤ n) :
    work xs ≤ xs.length * 17 ^ n := by
  induction xs with
  | nil => simp [work]
  | cons c cs ih =>
    have one : 17 ^ c.2 ≤ (17:Nat) ^ n :=
      Nat.pow_le_pow_right (by decide) (below c (by simp))
    have tail := ih (fun x hx => below x (List.mem_cons_of_mem _ hx))
    rw [work, List.length_cons, Nat.add_mul, one_mul]
    omega

theorem schedule_decreases (step : Scheduled rest page todo) (link : Link)
    (fanout : (linksOf page).length ≤ 16)
    (back : ∀ c ∈ linksOf page, c.2 < link.2) :
    work todo < work (link :: rest) := by
  rw [step.exact, work_append,work]
  apply Nat.add_lt_add_right
  cases h : link.2 with
  | zero =>
    have empty : linksOf page = [] := by
      cases hp : linksOf page with
      | nil => rfl
      | cons c cs => exact False.elim (Nat.not_lt_zero _ (h ▸ back c (by simp [hp])))
    simp [empty,work]
  | succ n =>
    have bound := child_work (linksOf page) n (fun c hc => Nat.le_of_lt_succ (h ▸ back c hc))
    have le := Nat.mul_le_mul_right (17 ^ n) fanout
    have pos : 0 < (17:Nat) ^ n := Nat.pow_pos (by decide)
    rw [pow_succ]
    omega

end PersistCollectionsProofKernel.Maintenance
