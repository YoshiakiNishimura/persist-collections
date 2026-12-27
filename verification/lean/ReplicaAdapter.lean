import ReplicaPipeline

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaAdapter
open Aeneas Aeneas.Std Result ReplicaPipeline ReplicaCost
open Planner (addS subS)
open Planner.Folding (source)
open Adaptive.TypedGraph.AdaptiveReplication
open scoped Classical
noncomputable section

abbrev Bytes := List Std.U8
abbrev N := Std.Usize
def comparisons (a b : Bytes) := (a.zip b).map fun p => decide (p.1 = p.2)
def common (a b : Bytes) := ((comparisons a b).takeWhile id).length

theorem matched (a b : Bytes) (n : N) (small : n.val + a.length < 2^UScalarTy.Usize.numBits) :
    ∃ k, replica.matched_loop source (a.zip b) n = ok k ∧ k.val = n.val + common a b := by
  induction a generalizing b n with
  | nil =>
    unfold replica.matched_loop
    rw [loop]
    simp [replica.matched_loop.body,source,common,comparisons]
  | cons x xs ih =>
    unfold replica.matched_loop
    rw [loop]
    cases b with
    | nil => simp [replica.matched_loop.body,source,common,comparisons]
    | cons y ys =>
      by_cases eq : x = y
      · subst y
        simp only [List.length_cons] at small
        obtain ⟨i,inc,v⟩ := addS n 1#usize (by change n.val + 1 < _; omega)
        change i.val = n.val + 1 at v
        obtain ⟨k,next,len⟩ := ih ys i (by omega)
        have step : replica.matched_loop.body source ((x::xs).zip (x::ys)) n =
            ok (ControlFlow.cont (xs.zip ys,i)) := by
          simp [replica.matched_loop.body,source,inc]
        refine ⟨k,?_,?_⟩
        · simp only [step,bind_ok]; exact next
        · simp [common,comparisons] at len ⊢; omega
      · have ne : x.val ≠ y.val := fun h => eq (UScalar.eq_of_val_eq h)
        simp [replica.matched_loop.body,source,common,comparisons,ne,eq,bne_iff_ne]

theorem prefixLaw (a b : Bytes) :
    common a b ≤ a.length ∧ common a b ≤ b.length ∧
      a.take (common a b) = b.take (common a b) := by
  induction a generalizing b with
  | nil => simp [common,comparisons]
  | cons x xs ih =>
    cases b with
    | nil => simp [common,comparisons]
    | cons y ys =>
      by_cases eq : x=y
      · subst y; simpa [common,comparisons] using ih ys
      · simp [common,comparisons,eq]

theorem page (a b : Bytes) (u v : N) (ha : u.val=a.length) (hb : v.val=b.length) :
    ∃ k, replica.matched source (a.zip b) = ok k ∧
      replica.equal_len u v k = ok (decide (a=b)) := by
  obtain ⟨k,h,e⟩ := matched a b 0#usize (by simpa [← ha] using u.hBounds)
  have kv : k.val = common a b := by simpa using e
  have iff : u = v ∧ k = u ↔ a=b := by
    constructor
    · rintro ⟨rfl,rfl⟩
      have eq := (prefixLaw a b).2.2
      rwa [List.take_of_length_le (by omega : a.length ≤ common a b),
        List.take_of_length_le (by omega : b.length ≤ common a b)] at eq
    · rintro rfl
      have same : ∀ z : Bytes, common z z = z.length := by
        intro z; induction z <;> simp_all [common,comparisons]
      exact ⟨UScalar.eq_of_val_eq (by omega),UScalar.eq_of_val_eq (by rw [kv,same,ha])⟩
  refine ⟨k,h,?_⟩
  by_cases l : u = v
  · simp only [replica.equal_len,l,ite_true]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simpa [l] using iff
  · simp [replica.equal_len,l,← iff]

def suffixLen (a b : Bytes) (l : Nat) :=
  common (a.drop l).reverse (b.drop l).reverse

theorem edit (a b : Bytes) (u v : N) (ha : u.val=a.length) (hb : v.val=b.length) :
    ∃ l r e, replica.matched source (a.zip b) = ok l ∧
      replica.matched source ((a.drop l.val).reverse.zip (b.drop l.val).reverse) = ok r ∧
      replica.bounds u v l r = ok (some (l,e)) ∧
      l.val = common a b ∧ r.val = suffixLen a b l.val ∧
      l.val ≤ e.val ∧ e.val ≤ b.length ∧ l.val+r.val ≤ a.length ∧
      e.val = b.length-r.val ∧
      a.take l.val ++ (b.take e.val).drop l.val ++ a.drop (a.length-r.val) = b := by
  obtain ⟨l,h,lv⟩ := matched a b 0#usize (by simpa [← ha] using u.hBounds)
  have ll : l.val = common a b := by simpa using lv
  obtain ⟨al,bl,pre⟩ := prefixLaw a b
  rw [← ll] at al bl pre
  obtain ⟨r,h2,rv⟩ := matched (a.drop l.val).reverse (b.drop l.val).reverse 0#usize
    (by simp only [List.length_reverse,List.length_drop]; have := u.hBounds; change 0 + _ < 2^UScalarTy.Usize.numBits; omega)
  have rr : r.val = suffixLen a b l.val := by simpa [suffixLen] using rv
  obtain ⟨ar,br,post⟩ := prefixLaw (a.drop l.val).reverse (b.drop l.val).reverse
  unfold suffixLen at rr
  rw [← rr] at ar br post
  simp only [List.length_reverse,List.length_drop] at ar br
  obtain ⟨e,ev,ve⟩ := subS v r (by omega)
  obtain ⟨i,iv,vi⟩ := subS u r (by omega)
  refine ⟨l,r,e,h,h2,?_,ll,rr,by omega,by omega,by omega,by omega,?_⟩
  · have a1 : ¬r>u := not_lt.mpr (show r.val ≤ u.val by omega)
    have a2 : ¬r>v := not_lt.mpr (show r.val ≤ v.val by omega)
    have a3 : ¬l>i := not_lt.mpr (show l.val ≤ i.val by omega)
    have a4 : ¬l>e := not_lt.mpr (show l.val ≤ e.val by omega)
    simp only [replica.bounds,a1,a2,ev,iv,a3,a4,ite_false,bind_ok]
  · have rev := congrArg List.reverse post
    simp only [List.take_reverse,List.reverse_reverse,List.length_drop,List.drop_drop] at rev
    rw [show l.val+(a.length-l.val-r.val)=a.length-r.val by omega,
        show l.val+(b.length-l.val-r.val)=e.val by omega] at rev
    have tt : (b.take e.val).take l.val = b.take l.val := by rw [List.take_take]; congr 1; omega
    rw [pre,rev,← tt,List.take_append_drop,List.take_append_drop]

def extent (l e : N) (p : Option (N × N)) :=
  match p with
  | none => e.val-l.val
  | some (a,b) => max e.val b.val - min l.val a.val

theorem drift (size l e : N) (p : Option (N × N)) :
    ∃ z, replica.drift size l e p = ok z ∧ z.val = min size.val (extent l e p) := by
  let lo := match p with | none => l | some (a,_) => if a<l then a else l
  let hi := match p with | none => e | some (_,b) => if b>e then b else e
  have spec : extent l e p = hi.val-lo.val := by
    rcases p with _|⟨a,b⟩
    · rfl
    · have lt : a<l ↔ a.val<l.val := Iff.rfl
      have gt : b>e ↔ e.val<b.val := Iff.rfl
      simp only [extent,hi,lo,lt,gt]
      split_ifs <;> omega
  have go : replica.drift size l e p = (do
      if hi < lo then ok 0#usize else
        let d ← hi - lo
        if d > size then ok size else ok d) := by
    rcases p with _|⟨a,b⟩
    · simp only [replica.drift,hi,lo,bind_ok,uncurry]
    · by_cases h : a<l <;> by_cases g : b>e <;> simp only [bind_ok,uncurry,ite_true,ite_false,replica.drift,h,g,hi,lo]
  rw [go,spec]
  split
  next h =>
    have : hi.val < lo.val := h
    exact ⟨_,rfl,by change 0 = _; omega⟩
  next h =>
    obtain ⟨z,sub,v⟩ := subS hi lo (le_of_not_gt h)
    simp only [sub,bind_ok]
    split
    next h => have : size.val < z.val := h; exact ⟨_,rfl,by omega⟩
    next h => have : z.val ≤ size.val := le_of_not_gt h; exact ⟨_,rfl,by omega⟩

open replica.Barrier replica.Outcome
abbrev Trace := List replica.Barrier
def before (five : Bool) : Trace :=
  [Stage,Slot 0#usize,Slot 1#usize,Slot 2#usize] ++
  (if five then [Slot 3#usize,Slot 4#usize] else []) ++ [SyncStage,Rename]

/-- Record even a failing attempt. Fuel counts successful primitive calls
    before the first error. Cleanup failure is deliberately non-fatal. -/
def device : replica.Publication (Nat × Trace) where
  run s op := ok (decide (0 < s.1),s.1-1,s.2 ++ [op])

def outcome (five : Bool) (n : Nat) :=
  if n < (before five).length then Rejected
  else if n = (before five).length then Uncertain else Published

theorem publication (five : Bool) (n : Nat) :
    replica.publish device (n,[]) five =
      ok (outcome five n,n-((before five).length+2),
          (before five ++ [SyncParent,Retire]).take (n+1)) := by
  cases five <;> rcases n with _|_|_|_|_|_|_|_|_|_|n <;> simp [outcome,before,replica.publish,device]

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaAdapter
