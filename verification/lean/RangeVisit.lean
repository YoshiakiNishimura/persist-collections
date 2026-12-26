import PointGet

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.RangeVisit
open Aeneas Aeneas.Std Result
open PersistCollections PersistCollections.BPlusTree PersistCollections.BPlusTree.Cow
open PersistCollections.BPlusTree.Cow.Physical
open Routing (Index)

variable {S L B R E : Type} {ops : RangeRead S L B R E} {log : S → List Row}
variable {q : Interval} {n i : Index} {data : R} {rows : List Row}

/-- The log is a ghost observation of callback order. It need not be
    stored by the streaming Rust visitor. -/
def Emits (log : S → List Row) (s : S)
    (run : Result (core.result.Result Unit E × S)) (out : List Row) :=
  ∃ t, run = ok (.Ok (),t) ∧ log t = log s ++ out

structure Leaf (ops : RangeRead S L B R E) (log : S → List Row) (q : Interval)
    (data : R) (n : Index) (rows : List Row) : Prop where
  input : LeafSearch.Input ops.LeafKeysInst data n q.first rows
  within : ∀ s (i : Index) r, rows[i.val]? = some r →
    ops.within s data i = ok (decide (r.id ≤ q.last))
  emit : ∀ s (i : Index) r, rows[i.val]? = some r → r.id ≤ q.last →
    ∃ t, ops.emit s data i = ok (.Ok (),t) ∧ log t = log s ++ [r]

theorem head_tail {α : Type} {xs tail : List α} {a : α} {j : Nat}
    (suffix : xs.drop j = a :: tail) :
    j < xs.length ∧ xs[j]? = some a ∧ xs.drop (j+1) = tail := by
  have len := congrArg List.length suffix
  simp only [List.length_drop,List.length_cons] at len
  have h : j < xs.length := by omega
  rw [List.drop_eq_getElem_cons h] at suffix
  exact ⟨h,by rw [List.getElem?_eq_getElem h,(List.cons.inj suffix).1],(List.cons.inj suffix).2⟩

theorem rows_loop {rest : List Row} (leaf : Leaf ops log q data n rows) (s : S)
    (suffix : rows.drop i.val = rest) :
    Emits log s (visit_rows_loop ops s data n i)
      (rest.takeWhile (fun r => decide (r.id ≤ q.last))) := by
  have size := leaf.input.size
  induction rest generalizing s i with
  | nil =>
    have stop : i ≥ n := by
      change n.val ≤ i.val
      have := congrArg List.length suffix
      simp at this
      omega
    unfold visit_rows_loop
    rw [loop]
    exact ⟨s,by simp [visit_rows_loop.body,stop],by simp⟩
  | cons r tail ih =>
    obtain ⟨lt,atRow,next⟩ := head_tail suffix
    have go : ¬ i ≥ n := by change ¬ n.val ≤ i.val; omega
    unfold visit_rows_loop
    rw [loop]
    simp only [visit_rows_loop.body,go,↓reduceIte,leaf.within s i r atRow,bind_ok]
    by_cases hit : r.id ≤ q.last
    · obtain ⟨t,emit,append⟩ := leaf.emit s i r atRow hit
      obtain ⟨j,inc,step⟩ := Routing.plus i 1#usize n (by change i.val + 1 ≤ _; omega)
      change j.val = i.val + 1 at step
      obtain ⟨u,run,more⟩ := ih t (i := j) (by rw [step,next])
      simp only [hit,decide_true,↓reduceIte,emit,bind_ok,uncurry,inc]
      exact ⟨u,run,by simp [more,append,List.takeWhile,hit]⟩
    · exact ⟨s,by simp [hit],by simp [List.takeWhile,hit]⟩

theorem dropped (p : LeafSearch.Partition key rows pre hit post) :
    rows.dropWhile (fun r => decide (r.id < key)) = rows.drop pre.length := by
  rw [p.layout,List.drop_left]
  have all : ∀ xs : List Row, (∀ r ∈ xs, r.id < key) →
      (xs ++ (hit.toList ++ post)).dropWhile (fun r => decide (r.id < key)) =
        (hit.toList ++ post).dropWhile (fun r => decide (r.id < key)) := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
      intro h
      simp [h x (by simp),ih (fun r hr => h r (by simp [hr]))]
  rw [all pre p.left]
  cases hit with
  | some r => simp [p.middle r rfl]
  | none =>
    cases post with
    | nil => rfl
    | cons r rs => simp [Nat.not_lt.mpr (p.right r (by simp)).le]

theorem leaf_correct (leaf : Leaf ops log q data n rows) (s : S) :
    Emits log s (visit_rows ops s data n) (visit q (d+1) (.leaf rows)) := by
  obtain ⟨pre,hit,post,p⟩ := LeafSearch.partition q.first leaf.input.sorted
  obtain ⟨i,search,atPos⟩ := LeafSearch.search_exact leaf.input p
  rw [visit,dropped p,← atPos,visit_rows,search,bind_ok]
  cases hit <;> simp only [LeafSearch.answer,Option.isSome_some,Option.isSome_none,
    Bool.false_eq_true,↓reduceIte,bind_ok] <;> exact rows_loop leaf s rfl

/-- Local page effects for the pinned version. The read leaves the output
    unchanged. Child selection is specified only at valid indices. -/
def Layout (ops : RangeRead S L B R E) (log : S → List Row) (q : Interval) :
    Nat → L → Page → Prop
  | 0, _, _ => False
  | _+1, l, .leaf rs => ∀ s, ∃ data n t,
      ops.read s l = ok (.Ok (.Leaf data n),t) ∧ log t = log s ∧
      Leaf ops log q data n rs
  | d+1, l, .branch cs => ∀ s, ∃ b n t links,
      ops.read s l = ok (.Ok (.Branch b n),t) ∧ log t = log s ∧
      Routing.Input ops.FencesInst b n q.first links ∧
      links.map Prod.fst = cs.map Prod.fst ∧
      ∀ u (i : Index) c, cs[i.val]? = some c →
        ∃ child, ops.child u b i = ok (if c.1 ≤ q.last then some child else none) ∧
          Layout ops log q d child c.2

theorem children_correct {cs rest : List Child} {b : B}
    (ih : ∀ l page, Layout ops log q d l page → Valid d page →
      ∀ u, Emits log u (visit_page ops u l) (visit q d page))
    (size : n.val = cs.length)
    (valid : ∀ c ∈ cs, Valid d c.2)
    (access : ∀ u (i : Index) c, cs[i.val]? = some c →
      ∃ child, ops.child u b i = ok (if c.1 ≤ q.last then some child else none) ∧
        Layout ops log q d child c.2)
    (s : S) (suffix : cs.drop i.val = rest) :
    Emits log s (visit_children ops s b n i)
      ((rest.takeWhile (fun c => decide (c.1 ≤ q.last))).flatMap (fun c => visit q d c.2)) := by
  induction rest generalizing s i with
  | nil =>
    have stop : i ≥ n := by
      change n.val ≤ i.val
      have := congrArg List.length suffix
      simp at this
      omega
    rw [visit_children]
    exact ⟨s,by simp [stop],by simp⟩
  | cons c tail more =>
    obtain ⟨lt,atChild,next⟩ := head_tail suffix
    have go : ¬ i ≥ n := by change ¬ n.val ≤ i.val; omega
    obtain ⟨l,step,layout⟩ := access s i c atChild
    rw [visit_children]
    simp only [go,↓reduceIte,step,bind_ok]
    by_cases keep : c.1 ≤ q.last
    · obtain ⟨t,run,append⟩ := ih l c.2 layout (valid c (List.mem_of_getElem? atChild)) s
      obtain ⟨j,inc,eq⟩ := Routing.plus i 1#usize n (by change i.val + 1 ≤ _; omega)
      change j.val = i.val + 1 at eq
      obtain ⟨u,done,restLog⟩ := more t (i := j) (by rw [eq,next])
      simp only [keep,↓reduceIte,run,bind_ok,uncurry,inc]
      exact ⟨u,done,by simp [restLog,append,List.takeWhile,keep]⟩
    · exact ⟨s,by simp [keep],by simp [List.takeWhile,keep]⟩

theorem page_correct (layout : Layout ops log q depth l page)
    (valid : Valid depth page) (s : S) :
    Emits log s (visit_page ops s l) (visit q depth page) := by
  induction depth generalizing l page s with
  | zero => contradiction
  | succ d ih =>
    rw [visit_page]
    cases page with
    | leaf rs =>
      obtain ⟨data,n,t,read,same,leaf⟩ := layout s
      obtain ⟨u,run,append⟩ := leaf_correct (d := d) leaf t
      exact ⟨u,by simp only [read,bind_ok,uncurry,run],by rw [append,same]⟩
    | branch cs =>
      obtain ⟨b,n,t,links,read,same,input,keys,access⟩ := layout s
      obtain ⟨i,route,eq⟩ := Routing.child_index_exact input
      have size : n.val = cs.length := input.size.trans (by simpa using congrArg List.length keys)
      have pos : cs.drop i.val = seek q.first cs := by
        rw [seek_eq_partition cs q.first (valid.2.1.imp (fun h => h.1)),eq,
          Routing.index,Routing.cut_map links cs keys]
      have recStep : ∀ l page, Layout ops log q d l page → Valid d page →
          ∀ u, Emits log u (visit_page ops u l) (visit q d page) :=
        fun _ _ lay val u => ih lay val u
      obtain ⟨u,run,append⟩ := children_correct recStep size
        (fun c hc => (valid.2.2 c hc).1) access t pos
      exact ⟨u,by simp only [read,bind_ok,uncurry,route,run],by rw [append,same]; rfl⟩

def RootLayout (ops : RangeRead S L B R E) (log : S → List Row) (q : Interval)
    (root : Option L) (tree : Root) : Prop :=
  match root,tree.link with
  | none,none => True
  | some l,some c => Layout ops log q tree.depth l c.2
  | _,_ => False

theorem reversed (ops : RangeRead S L B R E) (root : Option L) (s : S)
    (rev : q.last < q.first) :
    range_visit ops s root (decide (q.first ≤ q.last)) = ok (.Ok (),s) := by
  simp [range_visit,Nat.not_le.mpr rev]

theorem visit_correct {tree : Root} (layout : RootLayout ops log q root tree)
    (exactTree : tree.Exact) (s : S) :
    Emits log s (range_visit ops s root (decide (q.first ≤ q.last)))
      (restrict tree.rows (.idBetween q)) := by
  obtain ⟨d,logical⟩ := tree
  cases root <;> cases logical <;> simp only [RootLayout] at layout
  · exact ⟨s,by simp [range_visit],by simp [restrict,Root.rows]⟩
  · rename_i l c
    have valid := exact_valid d c (exactTree c rfl)
    change Emits _ _ _ (rangeRows (flatten d c.2) q)
    rw [← visit_eq_rangeRows q d c.2 valid]
    by_cases ordered : q.first ≤ q.last
    · simp only [range_visit,ordered,decide_true,↓reduceIte]
      exact page_correct layout valid s
    · have rev := Nat.lt_of_not_ge ordered
      exact ⟨s,reversed _ _ _ rev,by simp [visit_reversed q d c.2 valid rev]⟩

theorem rows_ordered {tree : Root} (valid : tree.Exact) : orderedRows tree.rows := by
  obtain ⟨d,logical⟩ := tree
  cases logical with
  | none => exact List.Pairwise.nil
  | some c => exact flatten_ordered _ _ (exact_valid d c (valid c rfl))

/-- Strict ID order and exact membership, with no duplicate IDs.
    Only the newly emitted suffix is constrained. -/
theorem range_spec {tree : Root} (layout : RootLayout ops log q root tree)
    (valid : tree.Exact) (s : S) :
    ∃ t out, range_visit ops s root (decide (q.first ≤ q.last)) = ok (.Ok (),t) ∧
      log t = log s ++ out ∧ orderedRows out ∧ (out.map Row.id).Nodup ∧
      (∀ r, r ∈ out ↔ r ∈ tree.rows ∧ q.first ≤ r.id ∧ r.id ≤ q.last) := by
  obtain ⟨t,run,append⟩ := visit_correct layout valid s
  have order : orderedRows (restrict tree.rows (.idBetween q)) :=
    (rows_ordered valid).filter _
  refine ⟨t,_,run,append,order,?_,?_⟩
  · exact List.pairwise_map.mpr (order.imp (fun h => Nat.ne_of_lt h))
  · simp [restrict,Predicate.eval,Interval.contains]

/-- A pushed-down ID bound followed by the original predicate gives
    exactly the reference restriction, including multiplicity and order. -/
theorem predicate_scan {tree : Root} (pred : Predicate)
    (layout : RootLayout ops log pred.bounds root tree)
    (valid : tree.Exact) (ids : (State.mk tree.rows nextId).Valid) (s : S) :
    ∃ t out, range_visit ops s root (decide (pred.bounds.first ≤ pred.bounds.last)) =
        ok (.Ok (),t) ∧ log t = log s ++ out ∧ restrict out pred = restrict tree.rows pred := by
  obtain ⟨t,run,append⟩ := visit_correct layout valid s
  exact ⟨t,_,run,append,range_pushdown _ ids pred⟩

variable {reader : RangeRead S Link B R E} {codec : Codec} {file : Bytes}

/-- Local contracts on bytes in one published prefix. No scan or
    choice of child is assumed. The adapter tests the upper fence. -/
structure Adapter (reader : RangeRead S Link B R E) (log : S → List Row)
    (codec : Codec) (file : Bytes) (q : Interval) : Prop where
  fits : file.length ≤ maxId
  leaf : ∀ s l rs, PageWrite.decodeOne codec file l.2 = some (.leaf rs) →
    acceptable l.1 (.leaf rs) = true →
    ∃ data n t, reader.read s l = ok (.Ok (.Leaf data n),t) ∧ log t = log s ∧
      Leaf reader log q data n rs
  branch : ∀ s l cs, PageWrite.decodeOne codec file l.2 = some (.branch cs) →
    acceptable l.1 (.branch cs) = true →
    ∃ b n t, reader.read s l = ok (.Ok (.Branch b n),t) ∧ log t = log s ∧
      Routing.Input reader.FencesInst b n q.first cs ∧
      ∀ u (i : Index) (h : i.val < cs.length), reader.child u b i =
        ok (if cs[i.val].1 ≤ q.last then some cs[i.val] else none)

theorem physical_layout (a : Adapter reader log codec file q)
    (decoded : Physical.read codec file fuel l = some page)
    (valid : Exact depth (first,page)) :
    Layout reader log q depth l page := by
  induction depth generalizing fuel first page l with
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
            exact fun s => a.leaf s l rs h good
          | branch cs =>
            let f := Physical.read codec file k
            change (cs.mapM (fun c => (f c).map (c.1, ·))).map Page.branch = some page at decoded
            cases all : cs.mapM (fun c => (f c).map (c.1, ·)) with
            | none => simp [all] at decoded
            | some xs =>
              rw [all] at decoded
              cases decoded
              obtain ⟨keys,each⟩ := PointGet.children_read f cs xs all
              intro s
              obtain ⟨b,n,t,read,same,input,access⟩ := a.branch s l cs h good
              refine ⟨b,n,t,cs,read,same,input,keys,?_⟩
              intro u i c atSlot
              obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp atSlot
              have len : cs.length = xs.length := by simpa using congrArg List.length keys
              have bound : i.val < cs.length := by omega
              have fence : cs[i.val].1 = xs[i.val].1 := by
                have eq := congrArg (fun ys : List Nat => ys[i.val]?) keys
                simpa [List.getElem?_eq_getElem bound,List.getElem?_eq_getElem hi] using eq
              refine ⟨cs[i.val],?_,ih (each _ bound hi) (valid.2.2 _ (List.getElem_mem hi))⟩
              rw [access u i bound,fence]
        next => contradiction

theorem candidate_layout {tree : Root} {img : Image} {v : Generation}
    (backed : Backed codec history img) (member : v ∈ history.candidates)
    (rep : Represents v.view tree)
    (a : Adapter reader log codec (img.durable.take (img.roots v.number).endPos) q) :
    RootLayout reader log q (img.roots v.number).tree tree := by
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
          exact physical_layout a h valid
    next => contradiction

/-- The same specification for each confirmed or pending candidate,
    using that candidate's own bytes, length and logical witness. -/
theorem candidate_visit {img : Image} {v : Generation}
    (run : Maintained depth name codec history img) (member : v ∈ history.candidates)
    (a : Adapter reader log codec (img.durable.take (img.roots v.number).endPos) q) (s : S) :
    ∃ tree t out, Represents v.view tree ∧
      range_visit reader s (img.roots v.number).tree (decide (q.first ≤ q.last)) = ok (.Ok (),t) ∧
      log t = log s ++ out ∧ out = restrict tree.rows (.idBetween q) ∧
      orderedRows out ∧ (out.map Row.id).Nodup := by
  obtain ⟨logical,backed⟩ := run.invariant
  obtain ⟨tree,rep⟩ := (logical.preserves (empty_invariant _ _)).1.2 v member
  have layout := candidate_layout backed member rep a
  obtain ⟨t,done,append⟩ := visit_correct layout rep.2.1 s
  have order : orderedRows (restrict tree.rows (.idBetween q)) := (rows_ordered rep.2.1).filter _
  exact ⟨tree,t,_,rep,done,append,rfl,order,List.pairwise_map.mpr
    (order.imp (fun h => Nat.ne_of_lt h))⟩

/-- Callback rejection preserves its state, including any prior output. -/
theorem emit_error (bound : i.val < n.val) (within : ops.within s data i = ok true)
    (error : ops.emit s data i = ok (.Err e,t)) :
    visit_rows_loop ops s data n i = ok (.Err e,t) := by
  have go : ¬ i ≥ n := Nat.not_le.mpr bound
  unfold visit_rows_loop
  rw [loop]
  simp only [visit_rows_loop.body,go,↓reduceIte,within,bind_ok,error,uncurry]

theorem read_error (error : ops.read s l = ok (.Err e,t)) :
    visit_page ops s l = ok (.Err e,t) := by
  rw [visit_page]
  simp only [error,bind_ok,uncurry]

theorem child_error (bound : i.val < n.val) (child : ops.child s b i = ok (some l))
    (error : visit_page ops s l = ok (.Err e,t)) :
    visit_children ops s b n i = ok (.Err e,t) := by
  have go : ¬ i ≥ n := Nat.not_le.mpr bound
  rw [visit_children]
  simp only [go,↓reduceIte,child,bind_ok,error,uncurry]

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.RangeVisit
