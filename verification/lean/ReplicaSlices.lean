import ReplicaIO
namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaAdapter
open Aeneas Aeneas.Std Result
abbrev Buf := Slice Std.U8
def view (s : Buf) (rev : Bool) := if rev then s.val.reverse else s.val
theorem splitPage (s : Buf) :
    ∃ x y, replica.split_page s = ok (x,y) ∧ x.val = s.val.take 4096 ∧ y.val = s.val.drop 4096 := by
  simp only [replica.split_page]
  split
  next lt =>
    have h : s.val.length < 4096 := lt
    simp [core.slice.Slice.split_at,List.splitAt_eq,List.take_of_length_le h.le,
      List.drop_eq_nil_of_le h.le]
  next ge =>
    have h : 4096 ≤ s.val.length := le_of_not_gt ge
    simp [core.slice.Slice.split_at,h,List.splitAt_eq]
theorem peel (s : Buf) (r : Bool) (x : Std.U8) (xs : List Std.U8) (h : view s r = x::xs) :
    ∃ t, replica.peel s r = ok (x,t) ∧ view t r = xs := by
  cases r with
  | false =>
    change s.val = x::xs at h
    have pos : 1 ≤ s.length := by simp [h]
    simp [replica.peel,Slice.index_usize,h,core.slice.index.SliceIndexRangeFromUsizeSlice.index,view]
  | true =>
    have rev : s.val = xs.reverse ++ [x] := by
      change s.val.reverse = x::xs at h
      simpa using congrArg List.reverse h
    obtain ⟨i,sub,len⟩ := Planner.subS s.len 1#usize (by simp [rev])
    have vi : i.val = xs.length := by simpa [rev] using len
    have get : s.val[i.val]? = some x := by
      rw [rev,vi,List.getElem?_append_right (by simp)]
      simp
    have le : i.val ≤ s.length := by simp [rev,vi]
    simp [replica.peel,sub,Slice.index_usize,get,core.slice.index.SliceIndexRangeToUsizeSlice.index,le,view]
    rw [rev,vi,List.take_append_of_le_length (by simp)]
    rw [List.take_of_length_le (by simp), List.reverse_reverse]

abbrev pairs := replica.Pairs.Insts.Persist_collections_proof_kernelFoldingSourcePairU8U8
theorem pairLaw (a b : Buf) (rev : Bool) (x y : Std.U8) (xs ys : List Std.U8)
    (ha : view a rev = x::xs) (hb : view b rev = y::ys) :
    ∃ u v, replica.Pairs.Insts.Persist_collections_proof_kernelFoldingSourcePairU8U8.next_item ⟨a,b,rev⟩ = ok (some (x,y),⟨u,v,rev⟩) ∧
      view u rev = xs ∧ view v rev = ys := by
  obtain ⟨u,eq,hu⟩ := peel _ _ _ _ ha
  obtain ⟨v,eq',hv⟩ := peel _ _ _ _ hb
  have len : ∀ s, (view s rev).length = s.val.length := by intro s; cases rev <;> simp [view]
  have na : a.val.length ≠ 0 := by rw [← len,ha]; simp
  have nb : b.val.length ≠ 0 := by rw [← len,hb]; simp
  exact ⟨u,v,by simp [replica.Pairs.Insts.Persist_collections_proof_kernelFoldingSourcePairU8U8.next_item,na,nb,eq,eq'],hu,hv⟩

open Planner.Folding (source)
theorem pairLoop (rev : Bool) (xs ys : List Std.U8) (a b : Buf)
    (ha : view a rev = xs) (hb : view b rev = ys)
    (n : Std.Usize) (cap : n.val + xs.length < 2^UScalarTy.Usize.numBits) :
    replica.matched_loop pairs ⟨a,b,rev⟩ n = replica.matched_loop source (xs.zip ys) n := by
  have len : ∀ s, (view s rev).length = s.val.length := by intro s; cases rev <;> simp [view]
  induction xs generalizing ys a b n with
  | nil =>
    have z : a.val.length = 0 := by rw [← len,ha]; rfl
    unfold replica.matched_loop
    conv => lhs; rw [loop]
    conv => rhs; rw [loop]
    simp [replica.matched_loop.body,source,replica.Pairs.Insts.Persist_collections_proof_kernelFoldingSourcePairU8U8.next_item,z]
  | cons x xs ih =>
    unfold replica.matched_loop
    conv => lhs; rw [loop]
    conv => rhs; rw [loop]
    cases ys with
    | nil =>
      have na : a.val.length ≠ 0 := by rw [← len,ha]; simp
      have z : b.val.length = 0 := by rw [← len,hb]; rfl
      simp [replica.matched_loop.body,source,replica.Pairs.Insts.Persist_collections_proof_kernelFoldingSourcePairU8U8.next_item,z,na]
    | cons y ys =>
      obtain ⟨u,v,h,hu,hv⟩ := pairLaw a b rev x y xs ys ha hb
      simp only [List.length_cons] at cap
      obtain ⟨i,inc,vi⟩ := Planner.addS n 1#usize (by change n.val+1 < _; omega)
      change i.val = n.val+1 at vi
      have step := ih ys u v hu hv i (by omega)
      by_cases eq : x=y
      · subst y
        simpa only [replica.matched_loop,replica.matched_loop.body,h,source,List.zip_cons_cons,
          bind_ok,uncurry,inc,bne_self_eq_false,Bool.false_eq_true,ite_false] using step
      · have ne : x.val ≠ y.val := fun h => eq (UScalar.eq_of_val_eq h)
        simp [replica.matched_loop.body,h,source,ne,bne_iff_ne]

theorem pairMatch (a b : Buf) (rev : Bool) :
    replica.matched pairs ⟨a,b,rev⟩ =
      replica.matched source ((view a rev).zip (view b rev)) := by
  apply pairLoop _ _ _ _ _ rfl rfl
  have h := a.len.hBounds
  cases rev <;> simpa [view] using h

def chunks (a b : List Std.U8) : List (List Std.U8 × List Std.U8) :=
  if b.length = 0 then [] else
    (a.take 4096,b.take 4096) :: chunks (a.drop 4096) (b.drop 4096)
termination_by b.length
decreasing_by simp; omega

theorem chunkLength (a b : List Std.U8) : (chunks a b).length ≤ b.length := by
  rw [chunks]
  split
  · simp
  · simp only [List.length_cons]
    have h := chunkLength (a.drop 4096) (b.drop 4096)
    simp only [List.length_drop] at h
    omega
termination_by b.length
decreasing_by simp; omega

theorem chunkExact (a b : List Std.U8) :
    (chunks a b).flatMap Prod.snd = b := by
  rw [chunks]
  split
  next h => simp [List.length_eq_zero_iff.mp h]
  · rw [List.flatMap_cons,chunkExact,List.take_append_drop]
termination_by b.length
decreasing_by simp; omega

abbrev pagesSrc := replica.Pages.Insts.Persist_collections_proof_kernelFoldingSourceBool
abbrev diffOps := replica.Changed.Insts.Persist_collections_proof_kernelFoldingStepBoolU64
def flags (a b : List Std.U8) := (chunks a b).map fun (x,y) => decide (x=y)

open ReplicaPipeline ReplicaCost
theorem pagesStep (a b : Buf) (pos : b.val.length ≠ 0) :
    ∃ u v, replica.Pages.Insts.Persist_collections_proof_kernelFoldingSourceBool.next_item ⟨a,b⟩ =
      ok (some (decide (a.val.take 4096 = b.val.take 4096)),⟨u,v⟩) ∧
      u.val = a.val.drop 4096 ∧ v.val = b.val.drop 4096 := by
  obtain ⟨x,u,sa,hx,hu⟩ := splitPage a
  obtain ⟨y,v,sb,hy,hv⟩ := splitPage b
  obtain ⟨k,match',equal⟩ := page x.val y.val x.len y.len rfl rfl
  have m : replica.matched pairs ⟨x,y,false⟩ = ok k :=
    (pairMatch x y false).trans match'
  rw [hx,hy] at equal
  refine ⟨u,v,?_,hu,hv⟩
  simp only [replica.Pages.Insts.Persist_collections_proof_kernelFoldingSourceBool.next_item,
    core.slice.Slice.is_empty,Slice.length,pos,decide_false,bind_ok,Bool.false_eq_true,ite_false,
    sa,sb,uncurry,m,equal]

theorem pageLoop (a b : Buf) (n : K) :
    folding.fold_loop pagesSrc diffOps ⟨a,b⟩ n () =
      ok ((flags a.val b.val).foldl changed n) := by
  unfold folding.fold_loop
  rw [loop]
  by_cases pos : b.val.length = 0
  · have nil : flags a.val b.val = [] := by unfold flags; rw [chunks]; simp [pos]
    simp [folding.fold_loop.body,replica.Pages.Insts.Persist_collections_proof_kernelFoldingSourceBool.next_item,pos,nil]
  obtain ⟨u,v,step,hu,hv⟩ := pagesStep a b pos
  let same := decide (a.val.take 4096 = b.val.take 4096)
  have body : folding.fold_loop.body pagesSrc diffOps () ⟨a,b⟩ n =
      ok (ControlFlow.cont (⟨u,v⟩,changed n same)) := by
    have reduce : replica.Changed.Insts.Persist_collections_proof_kernelFoldingStepBoolU64.apply () n same = ok (changed n same) := by
      cases same <;> simp [replica.Changed.Insts.Persist_collections_proof_kernelFoldingStepBoolU64.apply,changed,bump,addSpec]
    simp only [folding.fold_loop.body,step,bind_ok,uncurry]
    rw [reduce,bind_ok]
  have tail := pageLoop u v (changed n same)
  rw [hu,hv] at tail
  have cons : flags a.val b.val = same :: flags (a.val.drop 4096) (b.val.drop 4096) := by
    unfold flags; rw [chunks]; simp [pos,same]
  simp only [body,bind_ok,cons,List.foldl_cons]
  exact tail
termination_by b.val.length
decreasing_by rw [hv,List.length_drop]; omega

theorem edges (a b : Buf) {l z : N}
    (left : replica.matched source (a.val.zip b.val) = ok l)
    (right : replica.matched source ((a.val.drop l.val).reverse.zip (b.val.drop l.val).reverse) = ok z) :
    replica.edges a b = ok (l,z) := by
  obtain ⟨k,eq,h⟩ := matched a.val b.val 0#usize (by simpa using a.len.hBounds)
  have same : k=l := Result.ok_injective (eq.symm.trans left)
  have val : l.val = common a.val b.val := by simpa [same] using h
  obtain ⟨u,v,_⟩ := prefixLaw a.val b.val
  rw [← val] at u v
  have start : replica.matched pairs ⟨a,b,false⟩ = ok l := (pairMatch a b false).trans left
  have stop : replica.matched pairs ⟨a.drop l,b.drop l,true⟩ = ok z := by
    rw [pairMatch]; simpa [view] using right
  simp only [replica.edges,start,bind_ok]
  simp [core.slice.index.SliceIndexRangeFromUsizeSlice.index,u,v,stop]

theorem counted (a b : Buf) :
    ∃ k, replica.changed_pages a b = ok k ∧
      k.val = ((flags a.val b.val).filter (!·)).length ∧ k.val ≤ b.val.length := by
  have len : ((flags a.val b.val).filter (!·)).length ≤ b.val.length := by
    apply le_trans (List.length_filter_le _ _)
    simpa [flags] using chunkLength a.val b.val
  have bound : b.val.length ≤ Planner.limit := fits64 b.len
  refine ⟨_,pageLoop a b 0#u64,?_⟩
  rw [changedCount]
  simpa [min_eq_right (len.trans bound)] using len

open Adaptive.TypedGraph Adaptive.TypedGraph.AdaptiveReplication
open PersistCollections RepeatedRecoveryCTL RecoveryCTL.Mode
open MigrationCTL (engine)
open MigrationCTL.Phase
open scoped Classical
noncomputable section

/-- No comparison streams or page pairs are required from the caller. -/
theorem sliceEndToEnd (r : Raw) (old new base : Buf) (five : Bool) (prev : Option (N × N))
    (active : Layout) (pending : Option Layout) (n : Nat) :
    let a := old.val
    let b := new.val
    let obs := input r a b base.val (chunks a b) five prev
    let c : Control := ⟨active,pending⟩
    ∃ l z e d k, replica.edges old new = ok (l,z) ∧
      replica.changed_pages old new = ok k ∧ k.val ≤ b.length ∧
      (∀ t, (observed obs t).touched = k) ∧
      replica.bounds old.len new.len l z = ok (some (l,e)) ∧
      replica.drift new.len l e prev = ok d ∧
      (∀ t, (observed obs t).span.val = e.val-l.val ∧
        (observed obs t).laterPatch.val = max (observed obs t).delta.val d.val) ∧
      a.take l.val ++ (b.take e.val).drop l.val ++ a.drop (a.length-z.val) = b ∧
      ∃ space : K, space.val = min (min Planner.limit (r.blocks.val*r.blockSize.val)-r.reserve.val) r.ceiling.val ∧
      let t := roundMarket active obs space
      ((∀ y, ¬fits t y) ∧ ∀ result, execute active obs pending result = ok (c,false)) ∨
      (∃ q : Forecast, (∀ y, fits t y → Wins t q.winner y) ∧
        q.staging (choose c q).active ≤ q.space ∧
        execute active obs pending (success (outcome five n)) =
          ok ((if success (outcome five n) then choose c q else c),true) ∧
        Readable c q ∧
        ∀ w last, History c q (w,pinned,running) last → ∀ kept : Bool,
        let p := phase w five n
        ∃ bound, History c q (w,p,running) bound ∧
          Above (MigrationCTL.version w (Replication.chosen p kept)) bound ∧
          AG engine (w,p,recovered (Replication.chosen p kept)) (guarantee engine bound)) := by
  intro a b obs c
  obtain ⟨l,z,e,d,left,right,range',move,_,_,_,span,rebuild,space,budget,plans⟩ :=
    ioEndToEnd r a b base.val old.len new.len rfl rfl (chunks a b) five prev active pending n
  obtain ⟨k,run,_,le⟩ := counted old new
  have eq : k = (flags a b).foldl changed 0#u64 := Result.ok_injective (run.symm.trans (pageLoop old new _))
  refine ⟨l,z,e,d,k,edges old new left right,run,le,fun _ => eq.symm,range',move,span,rebuild,space,budget,?_⟩
  rcases plans with reject | ⟨q,best,fit,_,call,read,recover⟩
  · exact .inl reject
  · exact .inr ⟨q,best,fit,call,read,recover⟩
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaAdapter
