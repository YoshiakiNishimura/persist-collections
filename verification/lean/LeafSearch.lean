import Routing

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.LeafSearch
open Aeneas Aeneas.Std Result
open PersistCollections PersistCollections.BPlusTree PersistCollections.BPlusTree.Cow
open PersistCollections.BPlusTree.Cow.Physical
open Routing (Index minus plus half)

variable {K : Type} {ops : LeafKeys K} {arg : K} {n : Index}
variable {rows pre post : List Row} {key : Nat} {hit : Option Row}

structure Input (ops : LeafKeys K) (arg : K) (n : Index) (key : Nat) (rows : List Row) : Prop where
  size : n.val = rows.length
  sorted : orderedRows rows
  less : ∀ (i : Index) (h : i.val < rows.length),
    ops.less arg i = ok (decide (rows[i.val].id < key))
  equal : ∀ (i : Index) (h : i.val < rows.length),
    ops.equal arg i = ok (decide (rows[i.val].id = key))

/-- The middle contains the unique match, or is empty at the insertion gap. -/
structure Partition (key : Nat) (rows pre : List Row) (hit : Option Row) (post : List Row) : Prop where
  layout : rows = pre ++ (hit.toList ++ post)
  left : ∀ r ∈ pre, r.id < key
  middle : ∀ r ∈ hit, r.id = key
  right : ∀ r ∈ post, key < r.id

theorem partition (key : Nat) (sorted : orderedRows rows) :
    ∃ pre hit post, Partition key rows pre hit post := by
  induction rows with
  | nil => exact ⟨[],none,[],by constructor <;> simp⟩
  | cons a rows ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp sorted
    by_cases lt : a.id < key
    · obtain ⟨pre,h,post,p⟩ := ih tail
      refine ⟨a::pre,h,post,by simp [p.layout],?_,p.middle,p.right⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl|mem
      · exact lt
      · exact p.left _ mem
    by_cases eq : a.id = key
    · subst key
      exact ⟨[],some a,rows,rfl,by simp,by simp,first⟩
    · refine ⟨[],none,a::rows,rfl,by simp,by simp,?_⟩
      intro r hr
      rcases List.mem_cons.mp hr with rfl|mem
      · omega
      · have := first r mem; omega

theorem lower_bound (compare : ∀ i : Index, i.val < n.val →
      ops.less arg i = ok (decide (i.val < pos)))
    (lo hi : Index) (left : lo.val ≤ pos) (right : pos ≤ hi.val) (bound : hi.val ≤ n.val) :
    ∃ out : Index, leaf_search_loop ops arg lo hi = ok out ∧ out.val = pos := by
  induction width : hi.val - lo.val using Nat.strong_induction_on generalizing lo hi with
  | ind width ih =>
    unfold leaf_search_loop
    rw [loop]
    simp only [leaf_search_loop.body]
    split
    next lt =>
      change lo.val < hi.val at lt
      obtain ⟨gap,sub,len⟩ := minus hi lo lt.le
      obtain ⟨d,div,dh⟩ := half gap
      obtain ⟨mid,add,mh⟩ := plus lo d hi (by omega)
      have high : mid.val < hi.val := by omega
      rw [sub,bind_ok,div,bind_ok,add,bind_ok,compare mid (by omega),bind_ok]
      by_cases low : mid.val < pos
      · obtain ⟨next,inc,step⟩ := plus mid 1#usize hi (by change mid.val + 1 ≤ _; omega)
        change next.val = mid.val + 1 at step
        simp only [low,decide_true,↓reduceIte,inc,bind_ok]
        exact ih (hi.val-next.val) (by omega) next hi (by omega) right bound rfl
      · simp only [low,decide_false,Bool.false_eq_true,↓reduceIte,bind_ok]
        exact ih (mid.val-lo.val) (by omega) lo mid left (by omega) (by omega) rfl
    next ge =>
      change ¬ lo.val < hi.val at ge
      exact ⟨lo,by simp only [bind_ok],by omega⟩

theorem Partition.less (p : Partition key rows pre hit post) (i : Nat)
    (h : i < rows.length) : rows[i].id < key ↔ i < pre.length := by
  obtain ⟨rfl,left,middle,right⟩ := p
  by_cases lt : i < pre.length
  · rw [List.getElem_append_left lt]
    exact iff_of_true (left _ (List.getElem_mem lt)) lt
  · rw [List.getElem_append_right (Nat.le_of_not_gt lt)]
    refine iff_of_false ?_ lt
    have mem := List.getElem_mem (l := hit.toList ++ post) (n := i - pre.length)
      (by simp at h ⊢; omega)
    rcases List.mem_append.mp mem with mid|later
    · exact Nat.not_lt.mpr (middle _ (by simpa using mid)).ge
    · exact Nat.not_lt.mpr (right _ later).le

abbrev Answer := core.result.Result Index Index

def answer (hit : Option Row) (i : Index) : Answer :=
  if hit.isSome then .Ok i else .Err i

theorem search_exact (input : Input ops arg n key rows) (p : Partition key rows pre hit post) :
    ∃ i : Index, leaf_search ops arg n = ok (answer hit i) ∧ i.val = pre.length := by
  have len := input.size
  have size : pre.length ≤ rows.length := by rw [p.layout]; simp
  have cmp : ∀ i : Index, i.val < n.val →
      ops.less arg i = ok (decide (i.val < pre.length)) := by
    intro i h
    have within : i.val < rows.length := by omega
    rw [input.less i within]
    simp only [p.less i.val within]
  obtain ⟨i,h,eq⟩ := lower_bound cmp 0#usize n (Nat.zero_le _) (by omega) le_rfl
  refine ⟨i,?_,eq⟩
  rw [leaf_search,h,bind_ok]
  split
  next inside =>
    change i.val < n.val at inside
    rw [input.equal i (by omega),bind_ok]
    obtain ⟨rfl,_,middle,right⟩ := p
    rw [List.getElem_append_right (by omega)]
    simp only [eq,Nat.sub_self]
    cases hit with
    | some r => simp [answer,middle r rfl]
    | none =>
      cases post with
      | nil => simp at len; omega
      | cons r rs =>
        have ne := (right r (by simp)).ne'
        simp [answer,ne]
  next outside =>
    change ¬ i.val < n.val at outside
    cases hit with
    | none => rfl
    | some r => rw [p.layout] at len; simp at len; omega

/-- Concrete call and its local comparison contract, without any premise
    on the returned position. -/
def Run (key : Nat) (rows : List Row) (result : Answer) :=
  ∃ (K : Type) (ops : LeafKeys K) (arg : K) (n : Index),
    Input ops arg n key rows ∧ leaf_search ops arg n = ok result

theorem Run.found (run : Run key rows (.Ok i)) :
    ∃ pre r post, Partition key rows pre (some r) post ∧ i.val = pre.length := by
  obtain ⟨_,_,_,_,input,call⟩ := run
  obtain ⟨xs,h,ys,p⟩ := partition key input.sorted
  obtain ⟨j,eq,len⟩ := search_exact input p
  rw [call] at eq
  cases h with
  | none => simp [answer] at eq
  | some r =>
    simp [answer] at eq
    subst j
    exact ⟨xs,r,ys,p,len⟩

theorem Run.gap (run : Run key rows (.Err i)) :
    ∃ pre post, Partition key rows pre none post ∧ i.val = pre.length := by
  obtain ⟨_,_,_,_,input,call⟩ := run
  obtain ⟨xs,h,ys,p⟩ := partition key input.sorted
  obtain ⟨j,eq,len⟩ := search_exact input p
  rw [call] at eq
  cases h with
  | some r => simp [answer] at eq
  | none =>
    simp [answer] at eq
    subst j
    exact ⟨xs,ys,p,len⟩

theorem Run.lookup (run : Run key rows (.Ok i)) :
    ∃ r, rows[i.val]? = some r ∧ r.id = key ∧ ∀ x ∈ rows, x.id = key → x = r := by
  obtain ⟨xs,r,ys,p,len⟩ := run.found
  refine ⟨r,?_,p.middle _ rfl,?_⟩
  · simp [p.layout,len]
  · intro x mem eq
    rw [p.layout] at mem
    simp only [Option.toList_some,List.singleton_append,List.mem_append,List.mem_cons] at mem
    rcases mem with left|same|right
    · have := p.left x left; omega
    · exact same
    · have := p.right x right; omega

theorem Run.absent (run : Run key rows (.Err i)) :
    i.val ≤ rows.length ∧ ∀ x ∈ rows, x.id ≠ key := by
  obtain ⟨xs,ys,p,len⟩ := run.gap
  rw [p.layout]
  refine ⟨by simp [len],?_⟩
  intro x mem
  simp at mem
  rcases mem with left|right
  · exact (p.left x left).ne
  · exact (p.right x right).ne'

theorem insert_at (row : Row) (xs ys : List Row)
    (left : ∀ x ∈ xs, x.id < row.id) :
    insertRow row (xs ++ ys) = (insertRow row ys).map (xs ++ ·) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have lt := left x (by simp)
    simp [insertRow,Nat.not_lt.mpr lt.le,lt.ne',ih (fun y hy => left y (by simp [hy]))]
    cases insertRow row ys <;> rfl

theorem inserted (row : Row) (run : Run row.id rows (.Err i)) :
    editRows (.insert row) rows = some (rows.insertIdx i.val row) := by
  obtain ⟨xs,ys,p,len⟩ := run.gap
  rw [p.layout,len,editRows,insert_at _ _ _ p.left]
  have h : insertRow row ys = some (row::ys) := by
    cases ys with
    | nil => rfl
    | cons y rest => simp [insertRow,p.right y (by simp)]
  simp [h]
  clear p len
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [List.insertIdx,ih]

theorem duplicate (row : Row) (run : Run row.id rows (.Ok i)) :
    editRows (.insert row) rows = none := by
  obtain ⟨xs,r,ys,p,len⟩ := run.found
  rw [p.layout,editRows,insert_at _ _ _ p.left]
  simp [insertRow,p.middle r rfl]

theorem deleted (run : Run key rows (.Ok i)) :
    editRows (.delete key) rows = some (rows.eraseIdx i.val) := by
  obtain ⟨xs,r,ys,p,len⟩ := run.found
  have left : xs.filter (fun x => x.id != key) = xs := by
    apply List.filter_eq_self.mpr
    intro x hx
    exact bne_iff_ne.mpr (p.left x hx).ne
  have right : ys.filter (fun x => x.id != key) = ys := by
    apply List.filter_eq_self.mpr
    intro x hx
    exact bne_iff_ne.mpr (p.right x hx).ne'
  have drop : (xs ++ r::ys).eraseIdx xs.length = xs ++ ys := by
    clear p len left
    induction xs with
    | nil => rfl
    | cons a xs ih => simp [ih]
  rw [p.layout,len,editRows]
  simp [p.middle r rfl,List.filter_append,left,right,drop]

theorem missing (run : Run key rows (.Err i)) : editRows (.delete key) rows = none := by
  have miss := run.absent.2
  simpa [editRows,List.any_eq_true] using miss

/-- Successful Rust Vec operations modeled by their positional effects. -/
inductive EditAt : Edit → List Row → List Row → Prop where
  | insert {rows : List Row} (row : Row) (run : Run row.id rows (.Err i)) :
      EditAt (.insert row) rows (rows.insertIdx i.val row)
  | delete {rows : List Row} {key : Nat} (run : Run key rows (.Ok i)) :
      EditAt (.delete key) rows (rows.eraseIdx i.val)

theorem EditAt.exact (atPos : EditAt edit rows updated) :
    editRows edit rows = some updated := by
  cases atPos with
  | insert row run => exact inserted row run
  | delete run => exact deleted run

theorem Run.sorted (run : Run key rows result) : orderedRows rows := by
  obtain ⟨_,_,_,_,input,_⟩ := run
  exact input.sorted

theorem EditAt.preserves (atPos : EditAt edit rows updated) :
    orderedRows updated ∧ ∀ r, r ∈ updated ↔ edit.Contains rows r := by
  apply editRows_spec edit rows updated _ atPos.exact
  cases atPos with
  | insert _ run | delete run => exact run.sorted

def get (rows : List Row) : Answer → Option Row
  | .Ok i => rows[i.val]?
  | .Err _ => none

theorem Run.get_iff (run : Run key rows result) (r : Row) :
    get rows result = some r ↔ r ∈ rows ∧ r.id = key := by
  cases result with
  | Ok i =>
    obtain ⟨x,h,hx,unique⟩ := run.lookup
    rw [get,h]
    constructor
    · intro eq
      cases eq
      exact ⟨List.mem_of_getElem? h,hx⟩
    · rintro ⟨mem,eq⟩
      rw [unique r mem eq]
  | Err i =>
    refine ⟨by simp [get],?_⟩
    rintro ⟨mem,eq⟩
    exact False.elim (run.absent.2 _ mem eq)

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.LeafSearch
