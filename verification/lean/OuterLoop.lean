import Walk

namespace PersistCollectionsProofKernel.Maintenance.Outer
open Aeneas Aeneas.Std Result
open PersistCollections PersistCollections.BPlusTree PersistCollections.BPlusTree.Cow
open PersistCollections.BPlusTree.Cow.Physical

variable {W L E : Type}

-- These equations expose one iteration of the generated partial fixpoint.
theorem empty (ops : PageWalk W L E) {s t : W}
    (pop : ops.pop s = ok (none,t)) :
    walk_pages ops s = ok (.Ok (),t) := by
  unfold walk_pages walk_pages_loop
  rw [loop]
  simp only [walk_pages_loop.body, pop, bind_ok, uncurry]

theorem failed (ops : PageWalk W L E) {s t u : W} {x : L} {e : E}
    (pop : ops.pop s = ok (some x,t)) (visit : ops.visit t x = ok (.Err e,u)) :
    walk_pages ops s = ok (.Err e,u) := by
  unfold walk_pages walk_pages_loop
  rw [loop]
  simp only [walk_pages_loop.body, pop, visit, bind_ok, uncurry]

theorem advance (ops : PageWalk W L E) {s t u : W} {x : L}
    (pop : ops.pop s = ok (some x,t)) (visit : ops.visit t x = ok (.Ok (),u)) :
    walk_pages ops s = walk_pages ops u := by
  unfold walk_pages walk_pages_loop
  rw [loop]
  simp only [walk_pages_loop.body, pop, visit, bind_ok, uncurry]

/-- Every callback returns. Only successful expansions need to satisfy
    fanout and backward-link checks. No assumption about whole-loop success. -/
def CheckedSteps (ops : PageWalk W L E) (todo : W → List Link) : Prop :=
  ∀ s, (∃ t, ops.pop s = ok (none,t)) ∨
    ∃ x t, ops.pop s = ok (some x,t) ∧
      ((∃ e u, ops.visit t x = ok (.Err e,u)) ∨
       ∃ u link rest page, ops.visit t x = ok (.Ok (),u) ∧
         todo s = link :: rest ∧ Scheduled rest page (todo u) ∧
         (linksOf page).length ≤ 16 ∧ ∀ c ∈ linksOf page, c.2 < link.2)

theorem terminates (ops : PageWalk W L E) (todo : W → List Link)
    (checkedSteps : CheckedSteps ops todo) (s : W) :
    ∃ result, walk_pages ops s = ok result := by
  induction h : work (todo s) using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    rcases checkedSteps s with ⟨t,pop⟩ | ⟨x,t,pop,err | success⟩
    · exact ⟨_,empty ops pop⟩
    · obtain ⟨e,u,bad⟩ := err
      exact ⟨_,failed ops pop bad⟩
    · obtain ⟨u,link,rest,page,step,eq,schedule,bound,back⟩ := success
      rw [advance ops pop step]
      rw [eq] at h
      exact ih _ (h ▸ schedule_decreases schedule link bound back) u rfl

def leafIds : DiskPage → List Nat
  | .leaf rows => rows.map Row.id
  | .branch _ => []

def checkIds (limit : Nat) (last : Nat) : List Nat → Option Nat
  | [] => some last
  | x :: xs => if last < x ∧ x < limit then checkIds limit x xs else none

theorem check_append (limit last : Nat) (xs ys : List Nat) :
    checkIds limit last (xs ++ ys) =
      (checkIds limit last xs).bind (fun n => checkIds limit n ys) := by
  induction xs generalizing last with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,checkIds]
    split
    · exact ih x
    · rfl

/-- Static subtree summaries. An address appears once per incoming path,
    so Nodup on the root expansion excludes aliases between siblings.
    The defining equations mention only decoded pages and child summaries. -/
structure TreeData (codec : Codec) (file : Bytes) where
  valid : Link → Prop
  page : Link → DiskPage
  extent : Link → Pair
  offsets : Link → List Nat
  ids : Link → List Nat
  limit : Nat
  decoded : ∀ l, valid l → Decoded codec file l (page l) (extent l)
  fanout : ∀ l, valid l → (linksOf (page l)).length ≤ 16
  back : ∀ l, valid l → ∀ c ∈ linksOf (page l), c.2 < l.2
  children : ∀ l, valid l → ∀ c ∈ linksOf (page l), valid c
  addresses : ∀ l, valid l →
    offsets l = l.2 :: (linksOf (page l)).flatMap offsets
  records : ∀ l, valid l →
    ids l = leafIds (page l) ++ (linksOf (page l)).flatMap ids

variable {codec : Codec} {file : Bytes}

/-- Concrete state observations. The adapter contract is local: a pop, a
    checked frame read, one successful map insert and a child scheduling step.
    Neither termination nor the resulting address set is a premise. -/
structure Adapter (ops : PageWalk W L E) (tree : TreeData codec file) where
  todo : W → List Link
  seen : W → List Pair
  last : W → Nat
  link : L → Link
  emptyPop : ∀ s, todo s = [] → ∃ t, ops.pop s = ok (none,t) ∧ seen t = seen s
  pop : ∀ s l rest, todo s = l :: rest →
    ∃ x t, ops.pop s = ok (some x,t) ∧ link x = l ∧ todo t = rest ∧
      seen t = seen s ∧ last t = last s
  expand : ∀ t x n, tree.valid (link x) →
    (link x).2 ∉ (seen t).map (fun g => g.1.val) →
    checkIds tree.limit (last t) (leafIds (tree.page (link x))) = some n →
    (todo t).length + (linksOf (tree.page (link x))).length ≤ Usize.max →
    ∃ u, ops.visit t x = ok (.Ok (),u) ∧ last u = n ∧
      Scheduled (todo t) (tree.page (link x)) (todo u) ∧
      ∀ g, g ∈ seen u ↔ g = tree.extent (link x) ∨ g ∈ seen t

def addresses (xs : List Pair) := xs.map (fun g => g.1.val)

variable {ops : PageWalk W L E} {tree : TreeData codec file}

/-- Loop invariant. The unvisited forest has no shared addresses, no overlap
    with visited addresses, and globally increasing leaf IDs. -/
structure Ready (a : Adapter ops tree) (s : W) : Prop where
  valid : ∀ l ∈ a.todo s, tree.valid l
  capacity : ((a.todo s).flatMap tree.offsets).length ≤ Usize.max
  unique : ((a.todo s).flatMap tree.offsets).Nodup
  disjoint : ∀ addr ∈ (a.todo s).flatMap tree.offsets, addr ∉ addresses (a.seen s)
  rows : ∃ n, checkIds tree.limit (a.last s) ((a.todo s).flatMap tree.ids) = some n

private theorem frontier_bound (roots : List Link) (valid : ∀ l ∈ roots, tree.valid l) :
    roots.length ≤ (roots.flatMap tree.offsets).length := by
  induction roots with
  | nil => simp
  | cons l ls ih =>
    have tail := ih (fun c hc => valid c (List.mem_cons_of_mem _ hc))
    rw [List.flatMap_cons,tree.addresses l (valid l (by simp))]
    simp only [List.length_append,List.length_cons]
    omega

theorem finish (a : Adapter ops tree) (s : W) (ready : Ready a s) :
    ∃ out delta, walk_pages ops s = ok (.Ok (),out) ∧
      Walk codec file (a.todo s) delta ∧
      addresses delta = (a.todo s).flatMap tree.offsets ∧
      ∀ g, g ∈ a.seen out ↔ g ∈ delta ∨ g ∈ a.seen s := by
  induction h : work (a.todo s) using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    cases frontier : a.todo s with
    | nil =>
      obtain ⟨t,pop,eq⟩ := a.emptyPop s frontier
      exact ⟨t,[],empty ops pop,.done,rfl,fun g => by simp [eq]⟩
    | cons l rest =>
      obtain ⟨valid,capacity,unique,disjoint,final,rows⟩ := ready
      rw [frontier] at valid capacity unique disjoint rows h
      have good := valid l (by simp)
      obtain ⟨x,t,pop,link,stack,seen,last⟩ := a.pop s l rest frontier
      have extent := (tree.decoded l good).ends.1
      rw [List.flatMap_cons,tree.addresses l good,List.cons_append] at capacity unique disjoint
      rw [List.length_cons,List.length_append] at capacity
      have restBound := frontier_bound (tree := tree) rest
        (fun c hc => valid c (List.mem_cons_of_mem _ hc))
      have childBound := frontier_bound (tree := tree) _ (tree.children l good)
      rw [List.flatMap_cons,tree.records l good,List.append_assoc,check_append] at rows
      cases keys : checkIds tree.limit (a.last s) (leafIds (tree.page l)) with
      | none => simp [keys] at rows
      | some next =>
        rw [keys] at rows
        obtain ⟨u,visit,lastU,schedule,insert⟩ := a.expand t x next (link ▸ good)
          (by rw [link,seen]; exact disjoint _ (by simp)) (by rw [last,link]; exact keys)
          (by rw [stack,link]; omega)
        rw [stack,link] at schedule
        simp only [link,seen] at insert
        have smaller := schedule_decreases schedule l (tree.fanout l good) (tree.back l good)
        have pending : (a.todo u).flatMap tree.offsets =
            (linksOf (tree.page l)).flatMap tree.offsets ++ rest.flatMap tree.offsets := by
          rw [schedule.exact,List.flatMap_append]
        obtain ⟨fresh,uniq⟩ := List.nodup_cons.mp unique
        have readyU : Ready a u := by
          constructor
          · rw [schedule.exact]
            intro c hc
            rcases List.mem_append.mp hc with child | sibling
            · exact tree.children l good c child
            · exact valid c (List.mem_cons_of_mem _ sibling)
          · rw [pending,List.length_append]; omega
          · rw [pending]; exact uniq
          · rw [pending]
            intro addr ha collision
            obtain ⟨g,hg,eq⟩ := List.mem_map.mp collision
            rcases (insert g).mp hg with rfl | old
            · exact fresh (by rwa [← extent,eq])
            · exact disjoint addr (List.mem_cons_of_mem _ ha) (List.mem_map.mpr ⟨g,old,eq⟩)
          · rw [lastU,schedule.exact,List.flatMap_append]
            exact ⟨final,rows⟩
        obtain ⟨out,tail,done,walk,offsets,contents⟩ := ih _ (smaller.trans_eq h) u readyU rfl
        rw [pending] at offsets
        refine ⟨out,tree.extent l :: tail, (advance ops pop visit).trans done,
          .visit (tree.decoded l good) schedule walk ?_ (fun _ => List.mem_cons),
          ?_, ?_⟩
        · intro g mem eq
          exact fresh (by rw [← offsets]; exact List.mem_map.mpr ⟨g,mem,eq.trans extent⟩)
        · rw [List.flatMap_cons,tree.addresses l good,List.cons_append]
          exact congrArg₂ List.cons extent offsets
        · intro g
          rw [contents,insert,List.mem_cons]
          tauto

/-- The map is observed in key order, while the proof builds its witness in
    DFS order. Membership, not enumeration order, determines coverage. -/
private theorem changeOrder (run : Walk codec file roots xs)
    (same : ∀ g, g ∈ ys ↔ g ∈ xs) : Walk codec file roots ys := by
  cases run with
  | done =>
    have eq : ys = [] := by
      cases ys with
      | nil => rfl
      | cons g gs => have := same g; simp at this
    rw [eq]
    exact .done
  | visit read schedule tail fresh insert =>
    exact .visit read schedule tail fresh (fun g => (same g).trans (insert g))

/-- The only global input conditions are on the tree, before the first pop. -/
structure Normal (tree : TreeData codec file) (roots : List Link) : Prop where
  valid : ∀ l ∈ roots, tree.valid l
  capacity : (roots.flatMap tree.offsets).length ≤ Usize.max
  unique : (roots.flatMap tree.offsets).Nodup
  rows : ∃ n, checkIds tree.limit 0 (roots.flatMap tree.ids) = some n

structure Initial (a : Adapter ops tree) (s : W) (roots : List Link) : Prop where
  todo : a.todo s = roots
  seen : a.seen s = []
  last : a.last s = 0

/-- Total correctness of the extracted Rust loop. No successful loop trace
    appears among the hypotheses. This includes the empty tree. -/
theorem total_exact (a : Adapter ops tree) (s : W)
    (init : Initial a s roots) (normal : Normal tree roots) :
    ∃ out, walk_pages ops s = ok (.Ok (),out) ∧
      Walk codec file roots (a.seen out) ∧
      ∀ addr, (∃ g ∈ a.seen out, g.1.val = addr) ↔
        ∃ r ∈ roots, PathTo codec file r addr := by
  have ready : Ready a s := by
    constructor
    · rw [init.todo]; exact normal.valid
    · rw [init.todo]; exact normal.capacity
    · rw [init.todo]; exact normal.unique
    · simp [addresses,init.seen]
    · rw [init.todo,init.last]; exact normal.rows
  obtain ⟨out,delta,done,run,_,contents⟩ := finish a s ready
  rw [init.todo] at run
  have mapWalk : Walk codec file roots (a.seen out) := by
    apply changeOrder run
    intro g
    simp [contents,init.seen]
  exact ⟨out,done,mapWalk,mapWalk.exact⟩

/-- Reclaim consumes precisely the returned map. This replaces the former
    successful-walk hypothesis by the initial state and static tree conditions. -/
theorem loop_reuse_recovery (run : Maintained depth name codec s image)
    (model : TreeData codec
      (image.durable.take (image.roots s.visible.number).endPos))
    (a : Adapter ops model) (input : W)
    (init : Initial a input (image.roots s.visible.number).tree.toList)
    (normal : Normal model (image.roots s.visible.number).tree.toList)
    (gs : List Pair) (eof lo size : Word) (start stop cut : Nat) (page : DiskPage)
    (len : size.val = (frame codec page).length)
    (limit : eof.val = image.durable.length)
    (found : firstFit lo size gs = ok (some (start,stop)))
    (restart : Restart s.afterConfirm kind disk next) (tail : Bytes) :
    ∃ out, walk_pages ops input = ok (.Ok (),out) ∧
      (nonoverlap 0 (a.seen out) →
       scan (boundaries eof 0#u64 (a.seen out)) 4096 = ok (gs.map natural) →
       next.visible = s.visible ∧ Recent next.visible s.confirmed ∧
      (load codec (splice image.durable start ((frame codec page).take cut) ++ tail)
        (image.roots next.visible.number)).map View.contents = some next.visible.view.contents) := by
  obtain ⟨out,done,walk,_⟩ := total_exact a input init normal
  refine ⟨out,done,?_⟩
  intro checkedOrder allocated
  exact walk_reuse_recovery run (a.seen out) gs eof lo size start stop cut page len limit
    walk checkedOrder allocated found restart tail

end PersistCollectionsProofKernel.Maintenance.Outer
