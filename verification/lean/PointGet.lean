import Recursive

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.PointGet
open Aeneas Aeneas.Std Result
open PersistCollections PersistCollections.BPlusTree PersistCollections.BPlusTree.Cow
open PersistCollections.BPlusTree.Cow.Physical
open Routing (Index)

variable {S L B R E : Type} {ops : PointRead S L B R String E}
variable {key : Nat} {rows : List Row}

/-- The reader exposes the same logical tree at a fixed version. Its
    callbacks describe one validated read and ordinary indexed access.
    No premise selects a child or specifies the answer to a lookup. -/
def Layout (ops : PointRead S L B R String E) (key : Nat) :
    Nat → S → L → Page → Prop
  | 0, _, _, _ => False
  | _+1, s, l, .leaf rows =>
    ∃ data n t, ops.read s l = ok (.Ok (.Leaf data n),t) ∧
      LeafSearch.Input ops.LeafKeysInst data n key rows ∧
      ∀ (i : Index) r, rows[i.val]? = some r → ops.value data i = ok r.text
  | d+1, s, l, .branch children =>
    ∃ data n t cs, ops.read s l = ok (.Ok (.Branch data n),t) ∧
      Routing.Input ops.FencesInst data n key cs ∧
      cs.map Prod.fst = children.map Prod.fst ∧
      ∀ (i : Index) (h : i.val < children.length),
        ∃ next, ops.child data i = ok next ∧ Layout ops key d t next children[i.val].2

def Correct (key : Nat) (rows : List Row) (answer : Option String) :=
  ∀ text, answer = some text ↔ (⟨key,text⟩ : Row) ∈ rows

theorem Correct.absent (h : Correct key rows answer) :
    answer = none ↔ ∀ r ∈ rows, r.id ≠ key := by
  constructor
  · rintro e ⟨k,text⟩ mem eq
    change k = key at eq
    subst k
    have found := (h text).mpr mem
    rw [e] at found
    contradiction
  · intro miss
    cases e : answer with
    | none => rfl
    | some text => exact False.elim (miss _ ((h text).mp e) rfl)

theorem advance (read : ops.read s l = ok (.Ok (.Branch data n),t))
    (route : child_index ops.FencesInst data n = ok i)
    (access : ops.child data i = ok next) :
    point_get_loop ops l s = point_get_loop ops next t := by
  unfold point_get_loop
  rw [loop]
  simp only [point_get_loop.body,read,bind_ok,uncurry,route,access]

theorem leaf (read : ops.read s l = ok (.Ok (.Leaf data n),t))
    (input : LeafSearch.Input ops.LeafKeysInst data n key rows)
    (value : ∀ (i : Index) r, rows[i.val]? = some r → ops.value data i = ok r.text) :
    ∃ answer, point_get_loop ops l s = ok (.Ok answer,t) ∧ Correct key rows answer := by
  obtain ⟨pre,hit,post,p⟩ := LeafSearch.partition key input.sorted
  obtain ⟨i,run,_⟩ := LeafSearch.search_exact input p
  have witness : LeafSearch.Run key rows (LeafSearch.answer hit i) := ⟨_,_,_,_,input,run⟩
  unfold point_get_loop
  rw [loop]
  simp only [point_get_loop.body,read,bind_ok,uncurry,run]
  cases hit with
  | none =>
    refine ⟨none,by simp only [LeafSearch.answer,Option.isSome_none,Bool.false_eq_true,↓reduceIte,bind_ok],?_⟩
    intro text
    simpa [LeafSearch.get,LeafSearch.answer] using witness.get_iff ⟨key,text⟩
  | some row =>
    change LeafSearch.Run key rows (.Ok i) at witness
    obtain ⟨r,atRow,id,_⟩ := witness.lookup
    refine ⟨some r.text,?_,?_⟩
    · simp [LeafSearch.answer,value i r atRow]
    · intro text
      cases r with
      | mk k v =>
        change k = key at id
        subst k
        simpa [LeafSearch.get,atRow] using witness.get_iff ⟨key,text⟩

/-- Membership in the entire branch is equivalent to membership in
    the chosen child, even if the queried key does not occur. -/
theorem selected_iff {children : List Child} {row : Row}
    (forest : Forest d children) (keys : cs.map Prod.fst = children.map Prod.fst)
    (sel : Routing.Selected row.id cs child j) (bound : j < children.length) :
    row ∈ flatten d children[j].2 ↔ row ∈ childRows d children := by
  constructor
  · intro mem
    exact List.mem_flatMap.mpr ⟨_,List.getElem_mem bound,mem⟩
  · intro mem
    obtain ⟨c,hc,hit⟩ := List.mem_flatMap.mp mem
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hc
    have eq := sel.existing keys forest i hi hit
    subst j
    exact hit

theorem loop_correct {page : Page}
    (layout : Layout ops key depth s l page) (valid : Exact depth (first,page)) :
    ∃ answer t, point_get_loop ops l s = ok (.Ok answer,t) ∧
      Correct key (flatten depth page) answer := by
  induction depth generalizing page first s l with
  | zero => contradiction
  | succ d ih =>
    cases page with
    | leaf rows =>
      obtain ⟨data,n,t,read,input,value⟩ := layout
      obtain ⟨answer,run,correct⟩ := leaf read input value
      exact ⟨answer,t,run,correct⟩
    | branch children =>
      obtain ⟨data,n,t,cs,read,input,keys,access⟩ := layout
      have forest : Forest d children := ⟨valid.2.1,valid.2.2⟩
      obtain ⟨i,route,eq⟩ := Routing.child_index_exact input
      have hi : i.val < cs.length := eq.symm ▸ Routing.index_lt key input.nonempty
      have sizes : cs.length = children.length := by simpa using congrArg List.length keys
      have bound : i.val < children.length := by omega
      have sel : Routing.Selected key cs cs[i.val] i.val :=
        ⟨_,_,_,_,_,input,route,rfl,List.getElem?_eq_getElem hi⟩
      obtain ⟨next,child,sub⟩ := access i bound
      have exactChild := forest.2 _ (List.getElem_mem bound)
      obtain ⟨answer,u,run,correct⟩ := ih sub exactChild
      refine ⟨answer,u,(advance read route child).trans run,?_⟩
      intro text
      exact (correct text).trans (selected_iff (row := ⟨key,text⟩) forest keys sel bound)

def RootLayout (ops : PointRead S L B R String E) (key : Nat) (s : S) (root : Option L)
    (tree : Root) : Prop :=
  match root, tree.link with
  | none, none => True
  | some l, some c =>
    ops.below s l = ok (decide (key < c.1)) ∧ Layout ops key tree.depth s l c.2
  | _, _ => False

/-- Total successful lookup for any readable exact version. -/
theorem get_correct {tree : Root} (layout : RootLayout ops key s root tree)
    (valid : tree.Exact) :
    ∃ answer t, point_get ops s root = ok (.Ok answer,t) ∧ Correct key tree.rows answer := by
  obtain ⟨d,link⟩ := tree
  cases root <;> cases link <;> simp only [RootLayout] at layout
  · exact ⟨none,s,rfl,by simp [Correct,Root.rows]⟩
  · rename_i l c
    obtain ⟨below,pages⟩ := layout
    have exactRoot := valid c rfl
    rw [point_get,below,bind_ok]
    by_cases small : key < c.1
    · refine ⟨none,s,by simp [small],?_⟩
      intro text
      refine ⟨by simp, fun mem => ?_⟩
      have low : c.1 ≤ key := fence_le (r := ⟨key,text⟩) exactRoot mem
      omega
    · simp only [small,decide_false,Bool.false_eq_true,↓reduceIte]
      exact loop_correct pages exactRoot

theorem get_iff {tree : Root} (layout : RootLayout ops key s root tree)
    (valid : tree.Exact) (text : String) :
    (∃ t, point_get ops s root = ok (.Ok (some text),t)) ↔
      (⟨key,text⟩ : Row) ∈ tree.rows := by
  obtain ⟨answer,t,run,correct⟩ := get_correct layout valid
  rw [← correct text]
  constructor
  · rintro ⟨u,h⟩
    rw [run] at h
    cases Result.ok_injective h
    rfl
  · rintro rfl
    exact ⟨_,run⟩

theorem none_iff {tree : Root} (layout : RootLayout ops key s root tree)
    (valid : tree.Exact) :
    (∃ t, point_get ops s root = ok (.Ok none,t)) ↔
      ∀ r ∈ tree.rows, r.id ≠ key := by
  obtain ⟨answer,t,run,correct⟩ := get_correct layout valid
  rw [← correct.absent]
  constructor
  · rintro ⟨u,h⟩
    rw [run] at h
    cases Result.ok_injective h
    rfl
  · rintro rfl
    exact ⟨_,run⟩

/-- No readability assumption here. A read failure anywhere on the
    path returns the original error and the failing reader's state. -/
inductive Fault (ops : PointRead S L B R String E) : L → S → E → S → Prop where
  | here (read : ops.read s l = ok (.Err e,t)) : Fault ops l s e t
  | down (read : ops.read s l = ok (.Ok (.Branch data n),u))
      (route : child_index ops.FencesInst data n = ok i)
      (access : ops.child data i = ok next)
      (sub : Fault ops next u e t) : Fault ops l s e t

theorem Fault.propagates (fault : Fault ops l s e t) :
    point_get_loop ops l s = ok (.Err e,t) := by
  induction fault with
  | here read =>
    unfold point_get_loop
    rw [loop]
    simp only [point_get_loop.body,read,bind_ok,uncurry]
  | down read route access _ ih => exact (advance read route access).trans ih

theorem read_error (below : ops.below s l = ok false) (fault : Fault ops l s e t) :
    point_get ops s (some l) = ok (.Err e,t) := by
  simpa [point_get,below] using fault.propagates

/-- A successful physical read pairs every link with its decoded subtree
    in the same order, independent of which child will be selected. -/
theorem children_read (f : Link → Option Page) (links : List Link) (children : List Child)
    (h : links.mapM (fun l => (f l).map (l.1, ·)) = some children) :
    links.map Prod.fst = children.map Prod.fst ∧
    ∀ (i : Nat) (hl : i < links.length) (hc : i < children.length),
      f links[i] = some children[i].2 := by
  induction links generalizing children with
  | nil =>
    simp at h
    subst children
    simp
  | cons a links ih =>
    cases head : f a with
    | none => simp [List.mapM_cons,head,Bind.bind,Option.bind] at h
    | some p =>
      cases tail : links.mapM (fun l => (f l).map (l.1, ·)) with
      | none => simp [List.mapM_cons,head,tail,Bind.bind,Option.bind] at h
      | some xs =>
        simp [List.mapM_cons,head,tail,Bind.bind,Option.bind] at h
        subst children
        obtain ⟨keys,reads⟩ := ih xs tail
        refine ⟨by simp [keys],?_⟩
        intro i hl hc
        cases i with
        | zero => exact head
        | succ i => exact reads i (by simpa using hl) (by simpa using hc)

variable {reader : PointRead S Link B R String E} {codec : Codec} {file : Bytes}

/-- Local contracts for decoded pages in a fixed published prefix.
    These describe the effects of Rust Vec access and key comparisons. -/
structure Adapter (reader : PointRead S Link B R String E) (codec : Codec)
    (file : Bytes) (key : Nat) : Prop where
  fits : file.length ≤ maxId
  below : ∀ s l, reader.below s l = ok (decide (key < l.1))
  leaf : ∀ s l rs, PageWrite.decodeOne codec file l.2 = some (.leaf rs) →
    acceptable l.1 (.leaf rs) = true →
    ∃ data n t, reader.read s l = ok (.Ok (.Leaf data n),t) ∧
      LeafSearch.Input reader.LeafKeysInst data n key rs ∧
      ∀ (i : Index) r, rs[i.val]? = some r → reader.value data i = ok r.text
  branch : ∀ s l cs, PageWrite.decodeOne codec file l.2 = some (.branch cs) →
    acceptable l.1 (.branch cs) = true →
    ∃ data n t, reader.read s l = ok (.Ok (.Branch data n),t) ∧
      Routing.Input reader.FencesInst data n key cs ∧
      ∀ (i : Index) (h : i.val < cs.length), reader.child data i = ok cs[i.val]

theorem physical_layout (a : Adapter reader codec file key)
    (decoded : Physical.read codec file fuel l = some page)
    (valid : Exact depth (first,page)) (s : S) :
    Layout reader key depth s l page := by
  induction depth generalizing fuel first page s l with
  | zero => contradiction
  | succ d ih =>
    cases fuel with
    | zero => contradiction
    | succ k =>
      rw [Physical.read] at decoded
      cases h : readFrame codec file l.2 with
      | none => simp [h,Bind.bind,Option.bind] at decoded
      | some p =>
        simp only [h,Bind.bind,Option.bind] at decoded
        split at decoded
        next checks =>
          have good := (Bool.and_eq_true _ _).mp checks |>.1
          rw [← PageWrite.decodeOne_eq _ _ a.fits] at h
          cases p with
          | leaf rs =>
            cases decoded
            exact a.leaf s l rs h good
          | branch cs =>
            let f := Physical.read codec file k
            change (cs.mapM (fun c => (f c).map (c.1, ·))).map Page.branch = some page at decoded
            cases all : cs.mapM (fun c => (f c).map (c.1, ·)) with
            | none => simp [all] at decoded
            | some xs =>
              rw [all] at decoded
              cases decoded
              obtain ⟨keys,each⟩ := children_read f cs xs all
              obtain ⟨data,n,t,read,input,access⟩ := a.branch s l cs h good
              refine ⟨data,n,t,cs,read,input,keys,?_⟩
              intro i hi
              have len : cs.length = xs.length := by simpa using congrArg List.length keys
              have bound : i.val < cs.length := by omega
              exact ⟨_,access i bound,ih (each _ bound hi) (valid.2.2 _ (List.getElem_mem hi)) t⟩
        next => contradiction

/-- The fast rejection at the root uses the real minimum, including
    when the physical and logical trees have different depth budgets. -/
theorem first_key (decoded : Physical.read codec file fuel l = some page)
    (valid : Exact depth (first,page)) : l.1 = first := by
  cases depth with
  | zero => contradiction
  | succ d =>
    cases fuel with
    | zero => contradiction
    | succ k =>
      rw [Physical.read] at decoded
      cases h : readFrame codec file l.2 with
      | none => simp [h,Bind.bind,Option.bind] at decoded
      | some p =>
        simp only [h,Bind.bind,Option.bind] at decoded
        split at decoded
        next checks =>
          have good := (Bool.and_eq_true _ _).mp checks |>.1
          unfold acceptable at good
          have fence := (of_decide_eq_true good).1
          cases p with
          | leaf rs =>
            cases decoded
            obtain ⟨r,tail,eq,id⟩ := valid.1
            change rs = r::tail at eq
            subst rs
            simpa [id] using fence.symm
          | branch cs =>
            let f := Physical.read codec file k
            change (cs.mapM (fun c => (f c).map (c.1, ·))).map Page.branch = some page at decoded
            cases all : cs.mapM (fun c => (f c).map (c.1, ·)) with
            | none => simp [all] at decoded
            | some xs =>
              rw [all] at decoded
              cases decoded
              have keys := (children_read f cs xs all).1
              change (cs.map Prod.fst).head? = some l.1 at fence
              rw [keys] at fence
              cases xs with
              | nil => contradiction
              | cons c rest =>
                have child := valid.2.2 c (by simp)
                obtain ⟨r,rs,eq,id⟩ := valid.1
                cases d with
                | zero => contradiction
                | succ d =>
                  obtain ⟨a,tail,childEq,aid⟩ := child.1
                  change flatten (d+1) c.2 ++ childRows (d+1) rest = r::rs at eq
                  rw [childEq,List.cons_append] at eq
                  have ar := (List.cons.inj eq).1
                  have cl : c.1 = l.1 := by simpa using fence
                  exact cl.symm.trans (aid.symm.trans ((congrArg Row.id ar).trans id))
        next => contradiction

theorem candidate_layout {tree : Root} {img : Image} {v : Generation}
    (backed : Backed codec history img) (member : v ∈ history.candidates)
    (rep : Represents v.view tree)
    (a : Adapter reader codec (img.durable.take (img.roots v.number).endPos) key) (s : S) :
    RootLayout reader key s (img.roots v.number).tree tree := by
  have read := (backed v member).2 []
  simp only [List.append_nil] at read
  obtain ⟨d,logical⟩ := tree
  have same := rep.1
  change v.view.tree = logical.map Prod.snd at same
  cases physical : (img.roots v.number).tree with
  | none =>
    cases logical with
    | none => trivial
    | some c => simp [load,physical,View.contents,same] at read
  | some l =>
    simp only [load,physical,reopenTree] at read
    split at read
    next =>
      cases h : Physical.read codec (img.durable.take (img.roots v.number).endPos)
          (l.2 + 1) l with
      | none => simp [h] at read
      | some page =>
        simp only [h,Option.map_some,Option.some.injEq,View.contents] at read
        have eq := (congrArg (fun x => x.2.2.2) read).trans same
        cases logical with
        | none => contradiction
        | some c =>
          change some page = some c.2 at eq
          rw [Option.some.inj eq] at h
          have valid := rep.2.1 c rfl
          exact ⟨by rw [a.below,first_key h valid],physical_layout a h valid s⟩
    next => contradiction

/-- Any candidate in a maintained history has a logical witness. For that
    version get returns exactly its rows, or None exactly on absence. -/
theorem candidate_get {img : Image} {v : Generation}
    (run : Maintained depth name codec history img) (member : v ∈ history.candidates)
    (a : Adapter reader codec (img.durable.take (img.roots v.number).endPos) key) (s : S) :
    ∃ tree, Represents v.view tree ∧
      (∀ text, (∃ t, point_get reader s (img.roots v.number).tree = ok (.Ok (some text),t)) ↔
        (⟨key,text⟩ : Row) ∈ tree.rows) ∧
      ((∃ t, point_get reader s (img.roots v.number).tree = ok (.Ok none,t)) ↔
        ∀ r ∈ tree.rows, r.id ≠ key) := by
  obtain ⟨logical,backed⟩ := run.invariant
  obtain ⟨tree,rep⟩ := (logical.preserves (empty_invariant _ _)).1.2 v member
  have layout := candidate_layout backed member rep a s
  exact ⟨tree,rep,get_iff layout rep.2.1,none_iff layout rep.2.1⟩

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.PointGet
