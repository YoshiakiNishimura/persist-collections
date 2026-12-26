import LeafSearch

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive
open Aeneas Aeneas.Std Result
open PersistCollections PersistCollections.BPlusTree PersistCollections.BPlusTree.Cow
open PersistCollections.BPlusTree.Cow.Physical

variable {S L B O E : Type}
abbrev Answer (O E : Type) := core.result.Result (Option O) E

/-- Big-step semantics. A failed or missing child returns its own state
    immediately. Only the top call receives the caller's root flag. -/
inductive Eval (ops : TreeEdit S L B O E) :
    S → L → Bool → Answer O E → S → Prop where
  | error (h : ops.enter s l = ok (.Err e,t)) : Eval ops s l root (.Err e) t
  | missing (h : ops.enter s l = ok (.Ok .Missing,t)) : Eval ops s l root (.Ok none) t
  | leaf (h : ops.enter s l = ok (.Ok (.Leaf out),t)) :
      Eval ops s l root (.Ok (some out)) t
  | stop (h : ops.enter s l = ok (.Ok (.Branch b c),m))
      (sub : Eval ops m c false r t) (halt : ∀ x, r ≠ .Ok (some x)) :
      Eval ops s l root r t
  | failed (h : ops.enter s l = ok (.Ok (.Branch b c),m))
      (sub : Eval ops m c false (.Ok (some x)) u)
      (up : ops.rebuild u b x root = ok (.Err e,t)) : Eval ops s l root (.Err e) t
  | branch (h : ops.enter s l = ok (.Ok (.Branch b c),m))
      (sub : Eval ops m c false (.Ok (some x)) u)
      (up : ops.rebuild u b x root = ok (.Ok out,t)) :
      Eval ops s l root (.Ok (some out)) t

variable {ops : TreeEdit S L B O E}

theorem Eval.run (trace : Eval ops s l root r t) :
    rewrite ops s l root = ok (r,t) := by
  induction trace with
  | error h | missing h | leaf h =>
    rw [rewrite]
    simp only [h,bind_ok,uncurry]
  | failed h _ up ih | branch h _ up ih =>
    rw [rewrite]
    simp only [h,ih,up,bind_ok,uncurry]
  | @stop s l b c m r t root h _ halt ih =>
    rw [rewrite]
    simp only [h,ih,bind_ok,uncurry]
    cases r with
    | Err => rfl
    | Ok val =>
      cases val with
      | none => rfl
      | some x => exact False.elim (halt x rfl)

structure Total (ops : TreeEdit S L B O E) (rank : L → Nat) where
  valid : S → L → Prop
  enter : ∀ s l, valid s l → ∃ r t, ops.enter s l = ok (r,t)
  down : ∀ s l b c m, valid s l → ops.enter s l = ok (.Ok (.Branch b c),m) → valid m c ∧ rank c < rank l
  rebuild : ∀ u b x root, ∃ r t, ops.rebuild u b x root = ok (r,t)

theorem terminates (total : Total ops rank) (s : S) (l : L) (root : Bool) (valid : total.valid s l) :
    ∃ r t, Eval ops s l root r t := by
  induction n : rank l using Nat.strong_induction_on generalizing s l root with
  | ind n ih =>
    obtain ⟨r,m,h⟩ := total.enter s l valid
    cases r with
    | Err e => exact ⟨_,_,.error h⟩
    | Ok d =>
      cases d with
      | Missing => exact ⟨_,_,.missing h⟩
      | Leaf => exact ⟨_,_,.leaf h⟩
      | Branch b c =>
        obtain ⟨child,lt⟩ := total.down _ _ _ _ _ valid h
        obtain ⟨ans,u,sub⟩ := ih (rank c) (by omega) m c false child rfl
        cases ans with
        | Err => exact ⟨_,_,.stop h sub (by simp)⟩
        | Ok val =>
          cases val with
          | none => exact ⟨_,_,.stop h sub (by simp)⟩
          | some x =>
            obtain ⟨out,t,up⟩ := total.rebuild u b x root
            cases out with
            | Err => exact ⟨_,_,.failed h sub up⟩
            | Ok => exact ⟨_,_,.branch h sub up⟩

theorem exact_eval (total : Total ops rank) (valid : total.valid s l) :
    rewrite ops s l root = ok (r,t) ↔ Eval ops s l root r t := by
  refine ⟨fun h => ?_,Eval.run⟩
  obtain ⟨ans,u,trace⟩ := terminates total s l root valid
  rw [trace.run] at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact trace

/-- Local effects at one leaf. No recursive edit hypothesis. -/
structure LeafEffect (ctx : Context) (edit : Edit) (l : Link) (out : List Link) where
  rows : List Row
  updated : List Row
  parts : List (List Row)
  old : readFrame ctx.codec ctx.old l.2 = some (.leaf rows)
  position : LeafSearch.EditAt edit rows updated
  pieces : Pieces edit updated parts
  emit : Writes ctx (parts.map DiskPage.leaf) out

/-- A parent splices the returned links into its original slot. Deletion
    promotes exactly one child at the root instead of writing that branch. -/
inductive ParentEffect (ctx : Context) (edit : Edit) :
    Bool → List Link → List Link → Prop where
  | write (normal : ∀ key, edit = .delete key → root = true → cs.length ≠ 1)
      (pieces : Pieces edit cs parts)
      (emit : Writes ctx (parts.map DiskPage.branch) out) :
      ParentEffect ctx edit root cs out
  | promote (del : edit = .delete key) (n : Std.Usize) (len : n.val = cs.length)
      (yes : promote_child true n = ok true) (head : cs.head? = some sole) :
      ParentEffect ctx edit true cs [sole]

/-- The adapter invariant carries state from a completed child to its
    parent. The only page facts required are local reads and writes. -/
structure Adapter (ops : TreeEdit S L B O E) (ctx : Context) (edit : Edit) where
  link : L → Link
  output : O → List Link
  total : Total ops (fun x => (link x).2)
  done : S → L → O → S → Prop
  leaf : ∀ s l x t, total.valid s l → ops.enter s l = ok (.Ok (.Leaf x),t) →
    done s l x t ∧ Nonempty (LeafEffect ctx edit (link l) (output x))
  parent : ∀ s l b c m, total.valid s l → ops.enter s l = ok (.Ok (.Branch b c),m) →
    ∃ cs slot, readFrame ctx.codec ctx.old (link l).2 = some (.branch cs) ∧
      Routing.Selected edit.key cs (link c) slot ∧
      ∀ u x root y t, done m c x u → ops.rebuild u b x root = ok (.Ok y,t) →
        done s l y t ∧ ParentEffect ctx edit root (cs.take slot ++ output x ++ cs.drop (slot+1)) (output y)

variable {ctx : Context} {edit : Edit}

/-- Calls reachable by following the actual extracted descent. This includes
    the path taken before a miss or an error, without assuming a successful edit. -/
inductive Call (ops : TreeEdit S L B O E) (s : S) (l : L) : S → L → Prop where
  | start : Call ops s l s l
  | child (prev : Call ops s l u x)
      (step : ops.enter u x = ok (.Ok (.Branch b y),v)) : Call ops s l v y

theorem Call.valid (total : Total ops rank) (valid : total.valid s l)
    (call : Call ops s l u x) : total.valid u x := by
  induction call with
  | start => exact valid
  | child _ step ih => exact (total.down _ _ _ _ _ ih step).1

theorem routed_descent (a : Adapter ops ctx edit) (valid : a.total.valid s l)
    (call : Call ops s l u x) (step : ops.enter u x = ok (.Ok (.Branch b y),v)) :
    ∃ cs j, readFrame ctx.codec ctx.old (a.link x).2 = some (.branch cs) ∧
      Routing.Correct edit.key cs j ∧ j = Routing.index edit.key cs ∧
      cs[j]? = some (a.link y) := by
  obtain ⟨cs,j,old,sel,_⟩ := a.parent _ _ _ _ _ (call.valid a.total valid) step
  obtain ⟨correct,eq,_⟩ := sel.correct
  obtain ⟨_,_,_,_,_,_,_,_,lookup⟩ := sel
  exact ⟨cs,j,old,correct,eq,lookup⟩

/-- A row already present in a logical child cannot be skipped by an
    insertion or deletion searching for its ID at any recursive depth. -/
theorem routed_existing {row : Row} {children : List Child} (a : Adapter ops ctx edit)
    (valid : a.total.valid s l) (call : Call ops s l u x)
    (step : ops.enter u x = ok (.Ok (.Branch b y),v))
    (page : readFrame ctx.codec ctx.old (a.link x).2 = some (.branch cs))
    (keys : cs.map Prod.fst = children.map Prod.fst)
    (forest : Forest depth children) (key : edit.key = row.id)
    (i : Nat) (hi : i < children.length) (hit : row ∈ flatten depth children[i].2) :
    cs[i]? = some (a.link y) := by
  obtain ⟨links,j,old,sel,_⟩ := a.parent _ _ _ _ _ (call.valid a.total valid) step
  rw [page] at old
  cases old
  rw [key] at sel
  rw [sel.existing keys forest i hi hit]
  obtain ⟨_,_,_,_,_,_,_,_,lookup⟩ := sel
  exact lookup

/-- On the final branch, the same key selects the physical child and the
    exact row. The logical leaf is related to the decoded row list by equality. -/
theorem routed_lookup {row : Row} {children : List Child} (a : Adapter ops ctx edit)
    (valid : a.total.valid s l) (call : Call ops s l u x)
    (step : ops.enter u x = ok (.Ok (.Branch b y),v))
    (page : readFrame ctx.codec ctx.old (a.link x).2 = some (.branch cs))
    (keys : cs.map Prod.fst = children.map Prod.fst)
    (forest : Forest depth children) (key : edit.key = row.id)
    (i : Nat) (hi : i < children.length) (hit : row ∈ flatten depth children[i].2)
    (leaf : readFrame ctx.codec ctx.old (a.link y).2 =
      some (.leaf (flatten depth children[i].2)))
    (search : LeafSearch.Run edit.key (flatten depth children[i].2) result) :
    cs[i]? = some (a.link y) ∧
      ∃ rows, readFrame ctx.codec ctx.old (a.link y).2 = some (.leaf rows) ∧
        LeafSearch.get rows result = some row :=
  ⟨routed_existing a valid call step page keys forest key i hi hit,
   _,leaf,(search.get_iff row).mpr ⟨hit,key.symm⟩⟩

theorem ParentEffect.combine {l c : Link} {pre post : List Link}
    (old : readFrame ctx.codec ctx.old l.2 = some (.branch (pre ++ c :: post)))
    (sub : Rewrite ctx edit false c replacement)
    (effect : ParentEffect ctx edit root (pre ++ replacement ++ post) out) :
    Rewrite ctx edit root l out := by
  cases effect with
  | write _ pieces emit => exact .branch old sub pieces emit
  | promote del n len yes head => exact .collapse del old sub n len yes head

theorem Eval.refines (a : Adapter ops ctx edit) (trace : Eval ops s l root r t)
    (valid : a.total.valid s l) (success : r = .Ok (some x)) :
    a.done s l x t ∧ Rewrite ctx edit root (a.link l) (a.output x) := by
  induction trace generalizing x with
  | error | missing | failed => cases success
  | stop _ _ halt => exact False.elim (halt _ success)
  | leaf h =>
    cases success
    obtain ⟨done,⟨leaf⟩⟩ := a.leaf _ _ _ _ valid h
    exact ⟨done,.leaf leaf.old leaf.position.exact leaf.pieces leaf.emit⟩
  | branch h _ up ih =>
    cases success
    have child := (a.total.down _ _ _ _ _ valid h).1
    obtain ⟨done,sub⟩ := ih child rfl
    obtain ⟨cs,slot,old,selected,build⟩ := a.parent _ _ _ _ _ valid h
    rw [selected.correct.2.2] at old
    obtain ⟨endState,effect⟩ := build _ _ _ _ _ done up
    exact ⟨endState,ParentEffect.combine old sub effect⟩

theorem rewrite_refines (a : Adapter ops ctx edit) (valid : a.total.valid s l)
    (run : rewrite ops s l root = ok (.Ok (some x),t)) :
    Rewrite ctx edit root (a.link l) (a.output x) :=
  (Eval.refines a ((exact_eval a.total valid).mp run) valid rfl).2

/-- Missing propagates without any parent writes. Reads may change the
    adapter state (for example a stream cursor), but not its write log. -/
theorem missing_unchanged (total : Total ops rank) (valid : total.valid s l)
    (log : S → W)
    (miss : ∀ s l t, total.valid s l → ops.enter s l = ok (.Ok .Missing,t) → log t = log s)
    (down : ∀ s l b c m, total.valid s l → ops.enter s l = ok (.Ok (.Branch b c),m) →
      log m = log s)
    (run : rewrite ops s l root = ok (.Ok none,t)) : log t = log s := by
  have trace := (exact_eval total valid).mp run
  generalize eq : (core.result.Result.Ok none : Answer O E) = r at trace
  clear run
  induction trace with
  | missing h => exact miss _ _ _ valid h
  | error | leaf | failed | branch => cases eq
  | stop h _ _ ih =>
    have child := (total.down _ _ _ _ _ valid h).1
    exact (ih child eq).trans (down _ _ _ _ _ valid h)

/-- The missing return must originate at a leaf where the extracted
    search returned a gap. The local adapter only connects the return tags. -/
theorem missing_leaf {key : Nat} (a : Adapter ops ctx (.delete key))
    (valid : a.total.valid s l)
    (miss : ∀ u x v, a.total.valid u x → ops.enter u x = ok (.Ok .Missing,v) →
      ∃ rows i, readFrame ctx.codec ctx.old (a.link x).2 = some (.leaf rows) ∧
        LeafSearch.Run key rows (.Err i))
    (run : rewrite ops s l root = ok (.Ok none,t)) :
    ∃ u x rows, Call ops s l u x ∧
      readFrame ctx.codec ctx.old (a.link x).2 = some (.leaf rows) ∧
      editRows (.delete key) rows = none := by
  have trace := (exact_eval a.total valid).mp run
  suffices ∀ start first, Call ops s l start first →
      Eval ops start first root (.Ok none) t →
      ∃ u x rows, Call ops s l u x ∧
        readFrame ctx.codec ctx.old (a.link x).2 = some (.leaf rows) ∧
        editRows (.delete key) rows = none from this s l .start trace
  clear trace run
  intro start first call trace
  generalize eq : (core.result.Result.Ok none : Answer O E) = r at trace
  induction trace with
  | error | leaf | failed | branch => cases eq
  | missing h =>
    obtain ⟨rows,i,read,search⟩ := miss _ _ _ (call.valid a.total valid) h
    exact ⟨_,_,rows,call,read,LeafSearch.missing search⟩
  | stop h _ _ ih => exact ih (.child call h) eq

/-- The outer wrapper either adopts one link, promotes a split pair
    via a new branch, or clears the last leaf. -/
inductive Finish (ctx : Context) : Edit → List Link → Option Link → Prop where
  | one {e : Edit} : Finish ctx e [l] (some l)
  | split (out : Emitted ctx (.branch [a,b]) top) : Finish ctx (.insert row) [a,b] (some top)
  | empty : Finish ctx (.delete key) [] none

theorem Finish.change (sub : Rewrite ctx edit true l output)
    (finish : Finish ctx edit output newRoot) : Change ctx edit (some l) newRoot := by
  cases finish with
  | one => exact .replace sub
  | split out => exact .split sub out
  | empty => exact .clear sub

theorem recursive_change (a : Adapter ops ctx edit) (valid : a.total.valid state l)
    (run : rewrite ops state l true = ok (.Ok (some x),finalState))
    (finish : Finish ctx edit (a.output x) newRoot) :
    Change ctx edit (some (a.link l)) newRoot :=
  Finish.change (rewrite_refines a valid run) finish

/-- A nonempty old root now needs only one extracted Rust execution and
    local adapter facts, instead of a supplied recursive Rewrite trace. -/
theorem commit_recursive (prev : Updates depth name codec s img start init)
    (batch : Batch start init t gs used)
    (writes : Torn (reserved used) img.durable after)
    (op : Operation depth name s (s.afterRename txn view))
    (written : WrittenTree codec after view.tree file link)
    (size : file.length = t.val)
    (a : Adapter ops (context codec s img file used) edit)
    (old : (img.roots s.visible.number).tree = some (a.link l))
    (valid : a.total.valid state l)
    (run : rewrite ops state l true = ok (.Ok (some x),finalState))
    (finish : Finish (context codec s img file used) edit (a.output x) link)
    (walk : Walk codec file link.toList pages) :
    Updates depth name codec (s.afterRename txn view) (publish s img view file link) t gs := by
  have change := recursive_change a valid run finish
  rw [← old] at change
  exact commit_edit prev batch writes op written size change walk

/-- The insert adapter returns the left link and an optional split sibling.
    A two-link return needs just the write of the new root. -/
theorem insert_change {ops : TreeEdit S L B (Link × Option Link) E}
    (a : Adapter ops ctx (.insert row)) (valid : a.total.valid s l)
    (shape : ∀ pair, a.output pair = pair.1 :: pair.2.toList)
    (run : rewrite ops s l true = ok (.Ok (some (left,right)),t))
    (wrap : match right with
      | none => newRoot = left
      | some r => Emitted ctx (.branch [left,r]) newRoot) :
    Change ctx (.insert row) (some (a.link l)) (some newRoot) := by
  apply recursive_change a valid run
  rw [shape]
  cases right with
  | none =>
    change newRoot = left at wrap
    subst newRoot
    exact .one
  | some r => exact .split wrap

/-- The outer Some distinguishes a successful empty tree from a miss. -/
theorem delete_change {ops : TreeEdit S L B (Option Link) E}
    (a : Adapter ops ctx (.delete key)) (valid : a.total.valid s l)
    (shape : ∀ result, a.output result = result.toList)
    (run : rewrite ops s l true = ok (.Ok (some newRoot),t)) :
    Change ctx (.delete key) (some (a.link l)) newRoot := by
  apply recursive_change a valid run
  rw [shape]
  cases newRoot with
  | none => exact .empty
  | some => exact .one

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive
