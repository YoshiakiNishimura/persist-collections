import PointGet
import SessionProbes

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.PointGet
open Aeneas Aeneas.Std Result
open PersistCollections PersistCollections.BPlusTree PersistCollections.BPlusTree.Cow
open PersistCollectionsProofKernel.SessionCache

variable {S L B R E : Type} {ops : PointRead S L B R String E}
variable {key : Nat} {s t : S} {l : L}

-- Only a single callback is specified. Neither path nor final statistics
-- are provided by the adapter.
structure Meter (ops : PointRead S L B R String E) where
  hits : S → Std.U64
  misses : S → Std.U64
  address : L → Nat
  keys : S → List Nat
  charges : S → Charges
  valid : ∀ s, aligned (keys s) (charges s)
  tick : ∀ {s l page t}, ops.read s l = ok (page,t) →
    cache_probe (hits s) (misses s) ((charges s (address l)).isSome) =
        ok (hits t,misses t)

def Meter.snapshot (m : Meter ops) (s : S) (l : L) (f : Bool) : Probe :=
  ⟨m.address l,m.keys s,m.charges s,m.valid s,f⟩

def Counts (m : Meter ops) (s t : S) (ps : List Probe) :=
  run ps (m.hits s) (m.misses s) = ok (m.hits t,m.misses t)

theorem extend (m : Meter ops) (read : ops.read s l = ok (.Ok page,t))
    (rest : Counts m t u ps) : Counts m s u (m.snapshot s l false :: ps) := by
  have tick := m.tick read

  simp [Counts,run,resident,Meter.snapshot,tick]
  exact rest

theorem countedLoop (m : Meter ops) {page : Page}
    (layout : Layout ops key depth s l page) (valid : Exact depth (first,page)) :
    ∃ answer u ps, point_get_loop ops l s = ok (.Ok answer,u) ∧ Counts m s u ps ∧
      (attempted ps).length ≤ depth := by
  induction depth generalizing page first s l with
  | zero => contradiction
  | succ d ih =>
    cases page with
    | leaf rows =>
      obtain ⟨data,n,t,read,input,value⟩ := layout
      obtain ⟨answer,done,_⟩ := leaf read input value
      exact ⟨answer,t,_,done,extend m read (ps := []) (u := t) rfl,by simp [attempted,Meter.snapshot]⟩
    | branch children =>
      obtain ⟨data,n,t,cs,read,input,keys,access⟩ := layout
      obtain ⟨i,route,eq⟩ := Routing.child_index_exact input
      have hi : i.val < cs.length := eq.symm ▸ Routing.index_lt key input.nonempty
      have sizes : cs.length = children.length := by simpa using congrArg List.length keys
      have bound : i.val < children.length := by omega
      obtain ⟨next,child,sub⟩ := access i bound
      have forest : Forest d children := ⟨valid.2.1,valid.2.2⟩
      obtain ⟨answer,u,ps,done,count,len⟩ := ih sub (forest.2 _ (List.getElem_mem bound))
      exact ⟨answer,u,_,(advance read route child).trans done,extend m read count,
        by simp [attempted,Meter.snapshot,len]⟩

theorem countedFault (m : Meter ops) (fault : Fault ops l s e t) :
    ∃ ps, Counts m s t ps ∧ 0 < (attempted ps).length := by
  induction fault with
  | @here s l e t read =>
    have tick := m.tick read

    exact ⟨[m.snapshot s l true],by simp [Counts,run,resident,Meter.snapshot,tick],by simp [attempted]⟩
  | down read _ _ _ ih =>
    obtain ⟨ps,count,_⟩ := ih
    exact ⟨_,extend m read count,by simp [attempted]⟩

theorem Counts.totals {m : Meter ops} {ps : List Probe} (h : Counts m s t ps) :
    (m.hits t).val = min 18446744073709551615 ((m.hits s).val + (attempted ps).count true) ∧
    (m.misses t).val = min 18446744073709551615 ((m.misses s).val + (attempted ps).count false) := by
  obtain ⟨a,b,e,x,y⟩ := traceSpec ps (m.hits s) (m.misses s)
  unfold Counts at h
  rw [h] at e
  simp at e
  rw [e.1,e.2]
  exact ⟨x,y⟩

theorem countedGet (m : Meter ops) {tree : Root}
    (layout : RootLayout ops key s root tree) (valid : tree.Exact) :
    ∃ answer t ps, point_get ops s root = ok (.Ok answer,t) ∧
      Correct key tree.rows answer ∧ Counts m s t ps ∧ (attempted ps).length ≤ tree.depth := by
  obtain ⟨a,t,done,correct⟩ := get_correct layout valid
  refine ⟨a,t,?_⟩
  suffices ∃ ps, Counts m s t ps ∧ (attempted ps).length ≤ tree.depth by
    obtain ⟨ps,c,b⟩ := this
    exact ⟨ps,done,correct,c,b⟩
  obtain ⟨d,link⟩ := tree
  cases root <;> cases link <;> simp only [RootLayout] at layout
  · simp [point_get] at done
    exact ⟨[],by rw [← done.2]; rfl,by simp [attempted]⟩
  · rename_i l c
    obtain ⟨below,pages⟩ := layout
    rw [point_get,below,bind_ok] at done
    by_cases small : key < c.1
    · simp [small] at done
      exact ⟨[],by rw [← done.2]; rfl,by simp [attempted]⟩
    · simp only [small,decide_false,Bool.false_eq_true,↓reduceIte] at done
      obtain ⟨b,u,ps,exec,count,len⟩ := countedLoop m pages (valid c rfl)
      rw [done] at exec
      simp at exec
      rw [exec.2]
      exact ⟨ps,count,len⟩

theorem countedError (m : Meter ops) (below : ops.below s l = ok false)
    (fault : Fault ops l s e t) :
    point_get ops s (some l) = ok (.Err e,t) ∧
    ∃ ps, 0 < (attempted ps).length ∧
      (m.hits t).val = min 18446744073709551615 ((m.hits s).val + (attempted ps).count true) ∧
      (m.misses t).val = min 18446744073709551615 ((m.misses s).val + (attempted ps).count false) := by
  obtain ⟨ps,count,pos⟩ := countedFault m fault
  exact ⟨read_error below fault,ps,pos,count.totals⟩

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.PointGet
