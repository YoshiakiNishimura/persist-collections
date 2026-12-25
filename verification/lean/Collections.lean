import OuterLoop
import Std.Data.TreeMap
namespace PersistCollectionsProofKernel.Maintenance.Collections
open Aeneas Aeneas.Std Result WP
open PersistCollections PersistCollections.BPlusTree PersistCollections.BPlusTree.Cow
open PersistCollections.BPlusTree.Cow.Physical
abbrev Index := _root_.Std.TreeMap Word Word
abbrev Stack := alloc.vec.Vec Pair

local instance : _root_.Std.LawfulEqCmp (compare : Word → Word → Ordering) where
  eq_of_compare h := compare_eq_iff_eq.mp h

/-- Standard library models. These are executable definitions rather than
    hypotheses about the DFS result. The Rust wrappers contain no logic. -/
def popVec (s : Stack) : Result (Option Pair × Stack) :=
  ok (s.val.getLast?, alloc.vec.Vec.from s.val.dropLast (by
    rw [List.length_dropLast]
    exact Nat.le_trans (Nat.sub_le _ _) s.property))

def insertMap (m : Index) (k v : Word) : Result (Option Word × Index) :=
  ok (m[k]?, m.insert k v)

def pending (s : Stack) := s.val.reverse.map natural

theorem pop_empty (s : Stack) (h : pending s = []) : popVec s = ok (none,s) := by
  have empty : s.val = [] := by simpa [pending] using h
  unfold popVec
  have eq : s.val.dropLast = s.val := by simp [empty]
  simp [eq,show s.val.getLast? = none by simp [empty]]

theorem pop_cons (s : Stack) (h : pending s = l :: rest) :
    ∃ x t, popVec s = ok (some x,t) ∧ natural x = l ∧ pending t = rest := by
  unfold pending at h
  cases eq : s.val.reverse with
  | nil => simp [eq] at h
  | cons x xs =>
    rw [eq,List.map_cons] at h
    obtain ⟨a,b⟩ := List.cons.inj h
    have rev : s.val = (x :: xs).reverse := by rw [← eq,List.reverse_reverse]
    refine ⟨x,alloc.vec.Vec.from s.val.dropLast (by rw [List.length_dropLast]
                                                    exact (Nat.sub_le _ _).trans s.property),
      ?_,a,?_⟩
    · unfold popVec
      rw [← List.head?_reverse,eq]
      rfl
    · simp only [pending,alloc.vec.Vec.from_val,rev,List.dropLast_reverse,List.reverse_reverse]
      exact b

theorem lookup_insert (m : Index) (k v q : Word) :
    (m.insert k v)[q]? = if k = q then some v else m[q]? := by
  rw [_root_.Std.TreeMap.getElem?_insert]
  simp only [compare_eq_iff_eq]

theorem entries (m : Index) (g : Pair) :
    g ∈ m.toList ↔ m[g.1]? = some g.2 := by
  exact _root_.Std.TreeMap.mem_toList_iff_getElem?_eq_some

theorem missing (m : Index) (k : Word) (absent : k.val ∉ Outer.addresses m.toList) :
    m[k]? = none := by
  cases h : m[k]? with
  | none => rfl
  | some v => exact False.elim (absent (List.mem_map.mpr ⟨(k,v),(entries _ _).mpr h,rfl⟩))

theorem insert_fresh (m : Index) (k v : Word) (absent : m[k]? = none) (g : Pair) :
    g ∈ (m.insert k v).toList ↔ g = (k,v) ∨ g ∈ m.toList := by
  rcases g with ⟨x,y⟩
  rw [entries,entries,lookup_insert]
  by_cases eq : k = x
  · subst x; simp [absent,eq_comm]
  · simp [eq,Ne.symm eq]

private theorem value_of_spec {α : Type} {m : Result α} {p : α → Prop}
    (h : spec m p) : ∃ v, m = ok v ∧ p v := by
  cases m <;> simp_all

variable {R E : Type} {codec : Codec} {file : Bytes}

abbrev State (R E : Type) := Frontier R Pair Index E

/-- The remaining callback reads one frame and checks leaf IDs. Its result
    contains no information about the pending stack or visited map. -/
structure Reader (R E : Type) where
  read : R → Pair → Result (core.result.Result (Frame Pair) E × R)
  last : R → Nat
  duplicate : E

def storage (r : Reader R E) : WalkStorage R Pair Index E where
  coremarkerCopyInst := { cloneInst := { clone := fun x => ok x } }
  pop := popVec
  insert := insertMap
  duplicate := ok r.duplicate
  read := r.read

abbrev ops (r : Reader R E) :=
  Frontier.Insts.Persist_collections_proof_kernelPageWalk (storage r)

def childrenMatch (xs : Option Stack) : DiskPage → Prop
  | .leaf _ => xs = none
  | .branch links => ∃ children, xs = some children ∧ children.val.map natural = links

def Reads (r : Reader R E) (tree : Outer.TreeData codec file) : Prop :=
  ∀ source link n, tree.valid (natural link) →
    Outer.checkIds tree.limit (r.last source) (Outer.leafIds (tree.page (natural link))) = some n →
    ∃ source' frame, r.read source link = ok (.Ok frame, source') ∧
      r.last source' = n ∧ (frame.start,frame.end) = tree.extent (natural link) ∧
      childrenMatch frame.children (tree.page (natural link))

namespace Step
open Frontier.Insts
theorem pop (r : Reader R E) (s : State R E)
    (h : popVec s.stack = ok (x,t)) :
    (ops r).pop s = ok (x,{s with stack := t}) := by
  simp only [Persist_collections_proof_kernelPageWalk.pop,storage,h,bind_ok,uncurry]

theorem duplicate (r : Reader R E) (s : State R E) (x : Pair) (frame : Frame Pair)
    (read : r.read s.source x = ok (.Ok frame,source'))
    (hit : s.live[frame.start]? = some old) :
    (ops r).visit s x = ok (.Err r.duplicate,
      { s with source := source', live := s.live.insert frame.start frame.end }) := by
  simp only [Persist_collections_proof_kernelPageWalk.visit,storage,read,insertMap,hit,
    bind_ok,uncurry,core.option.Option.is_some]
  rfl

theorem visit (r : Reader R E) (s : State R E) (x : Pair) (frame : Frame Pair)
    (read : r.read s.source x = ok (.Ok frame,source'))
    (miss : s.live[frame.start]? = none)
    (matchPage : childrenMatch frame.children page)
    (space : (pending s.stack).length + (linksOf page).length ≤ Usize.max) :
    ∃ next, (ops r).visit s x = ok (.Ok (),
      ⟨source',next,s.live.insert frame.start frame.end⟩) ∧
      Scheduled (pending s.stack) page (pending next) := by
  simp only [Persist_collections_proof_kernelPageWalk.visit,storage,read,insertMap,miss,
    bind_ok,uncurry,core.option.Option.is_some]
  cases page with
  | leaf rows =>
    change frame.children = none at matchPage
    rw [matchPage]
    exact ⟨s.stack,rfl,.leaf _⟩
  | branch links =>
    obtain ⟨cs,hcs,rfl⟩ := matchPage
    rw [hcs]
    have capacity : s.stack.val.length + cs.len.val ≤ Usize.max := by
      simpa [pending,linksOf] using space
    have full : cs.len.val = cs.deref.val.length := by simp [alloc.vec.Vec.deref]
    have pushed := queue_exact (storage r).coremarkerCopyInst s.stack cs.deref cs.len full.le capacity
    obtain ⟨next,run,_⟩ := value_of_spec pushed
    refine ⟨next,?_,?_⟩
    · simp only [storage] at run
      simp [run]
    · rw [show cs.val = cs.deref.val by simp [alloc.vec.Vec.deref]]
      apply Scheduled.branch (storage r).coremarkerCopyInst s.stack cs.deref cs.len full capacity rfl
      rw [run]
      exact (spec_ok _).mpr rfl
/-- A duplicate replaces the value in the transient map, exactly as in
    Rust. The outer loop immediately returns Err, never a usable result. -/
theorem duplicate_stops (r : Reader R E) (s : State R E) (x : Pair) (t : Stack)
    (frame : Frame Pair) (popStack : popVec s.stack = ok (some x,t))
    (read : r.read s.source x = ok (.Ok frame,source'))
    (hit : s.live[frame.start]? = some old) :
    walk_pages (ops r) s = ok (.Err r.duplicate,
      ⟨source',t,s.live.insert frame.start frame.end⟩) := by
  exact Outer.failed _ (pop r s popStack)
    (duplicate r {s with stack := t} x frame read hit)

end Step

/-- The outer loop's former stack and insertion premises are theorems for
    this adapter. Only the frame reader remains a parameter. -/
def adapter (r : Reader R E) (tree : Outer.TreeData codec file) (reads : Reads r tree) :
    Outer.Adapter (ops r) tree where
  todo s := pending s.stack
  seen s := s.live.toList
  last s := r.last s.source
  link := natural
  emptyPop s h := ⟨s,Step.pop r s (pop_empty s.stack h),rfl⟩
  pop s _ _ h := by
    obtain ⟨x,t,eq,key,rest⟩ := pop_cons s.stack h
    exact ⟨x,_,Step.pop r s eq,key,rest,rfl,rfl⟩
  expand s x n valid fresh ids space := by
    obtain ⟨source',frame,read,last,extent,page⟩ := reads s.source x n valid ids
    have start : frame.start.val = (natural x).2 := by
      have bound := (tree.decoded _ valid).ends.1
      rw [← extent] at bound
      exact bound
    have miss := missing s.live frame.start (by rw [start]; exact fresh)
    obtain ⟨next,success,schedule⟩ := Step.visit r s x frame read miss page space
    refine ⟨_,success,last,schedule,?_⟩
    intro g
    rw [← extent]
    exact insert_fresh _ _ _ miss g

theorem total_exact (r : Reader R E) (tree : Outer.TreeData codec file)
    (reads : Reads r tree) (s : State R E) (roots : List Link)
    (stack : pending s.stack = roots) (empty : s.live = ∅) (last : r.last s.source = 0)
    (normal : Outer.Normal tree roots) :
    ∃ out, walk_pages (ops r) s = ok (.Ok (),out) ∧
      Walk codec file roots out.live.toList ∧
      ∀ addr, (∃ g ∈ out.live.toList, g.1.val = addr) ↔
        ∃ link ∈ roots, PathTo codec file link addr := by
  exact Outer.total_exact (adapter r tree reads) s
    ⟨stack,by change s.live.toList = []; rw [empty]; rfl,last⟩ normal

/-- Ordered iteration follows the u64 start key, not insertion order. -/
theorem iteration_order (m : Index) :
    (Outer.addresses m.toList).Pairwise (· < ·) := by
  have h := _root_.Std.TreeMap.ordered_keys (t := m)
  rw [← _root_.Std.TreeMap.map_fst_toList_eq_keys, List.pairwise_map] at h
  apply List.pairwise_map.mpr
  exact h.imp (fun cmp => compare_lt_iff_lt.mp cmp)

/-- Initial Vec::from_iter over an optional root and BTreeMap::new. -/
def initialState (E : Type) (source : R) (root : Option Pair) : State R E :=
  ⟨source, alloc.vec.Vec.from root.toList (by
    have h := Usize.bounds_eq
    cases root <;> simp [U32.max_eq,U64.max_eq] at *; omega), ∅⟩

theorem initial_pending (source : R) (root : Option Pair) :
    pending (initialState E source root).stack = (root.map natural).toList := by
  cases root <;> simp [pending,initialState]

theorem recovery (run : Maintained depth name codec s image)
    (tree : Outer.TreeData codec (image.durable.take (image.roots s.visible.number).endPos))
    (r : Reader R E) (reads : Reads r tree) (source : R) (root : Option Pair)
    (manifest : root.map natural = (image.roots s.visible.number).tree)
    (last : r.last source = 0)
    (normal : Outer.Normal tree (image.roots s.visible.number).tree.toList)
    (gs : List Pair) (eof lo size : Word) (start stop cut : Nat) (page : DiskPage)
    (len : size.val = (frame codec page).length)
    (limit : eof.val = image.durable.length)
    (found : firstFit lo size gs = ok (some (start,stop)))
    (restart : Restart s.afterConfirm kind disk next) (tail : Bytes) :
    ∃ out, walk_pages (ops r) (initialState E source root) = ok (.Ok (),out) ∧
      (nonoverlap 0 out.live.toList →
       scan (boundaries eof 0#u64 out.live.toList) 4096 = ok (gs.map natural) →
       next.visible = s.visible ∧ Recent next.visible s.confirmed ∧
       (load codec (splice image.durable start ((frame codec page).take cut) ++ tail)
         (image.roots next.visible.number)).map View.contents = some next.visible.view.contents) := by
  have stack := initial_pending (E := E) source root
  rw [manifest] at stack
  exact Outer.loop_reuse_recovery run tree (adapter r tree reads) (initialState E source root)
    ⟨stack,rfl,last⟩ normal gs eof lo size start stop cut page len limit found restart tail

end PersistCollectionsProofKernel.Maintenance.Collections
