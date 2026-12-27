import ReplicaEnvelope

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaStorage
open Aeneas Aeneas.Std Result
noncomputable section

def pageSize (total i : Nat) := min 4096 (total - i * 4096)

theorem pageOffset (total i : Nat) (valid : i < (total+4095)/4096) :
    i * 4096 < total ∧ 0 < pageSize total i ∧
    i * 4096 + pageSize total i = min total ((i+1)*4096) := by
  unfold pageSize
  omega

theorem pageSum (total n : Nat) :
    ((List.range n).map (pageSize total)).sum = min total (n*4096) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,pageSize]
    omega

private theorem sameSize (x y : Std.Usize) : x = y ↔ x.val = y.val :=
  ⟨fun h => by rw [h],UScalar.eq_of_val_eq⟩

theorem finalLen (x y : Std.Usize) :
    replica.final_len x y = ok true ↔ x.val = y.val := by
  simp [replica.final_len,sameSize]

theorem pageCount (t n : Std.Usize) :
    replica.valid_page_count t n = ok (decide (n.val = (t.val+4095)/4096)) := by
  simp only [replica.valid_page_count,bne_iff_ne,ne_eq,sameSize]
  split
  · simp_all
  split
  · obtain ⟨x,hx,vx⟩ := Planner.subS n 1#usize (by simp_all; omega)
    obtain ⟨y,hy,vy⟩ := Planner.subS t 1#usize (by simp_all; omega)
    obtain ⟨z,hz,vz⟩ := UScalar.div_spec y (y := 4096#usize) (by simp)
    simp only [hx,hy,hz,bind_ok,Result.ok.injEq,decide_eq_decide]
    simp at *
    omega
  · simp_all; omega

private theorem modPage (t : Std.Usize) :
    ∃ r, t % 4096#usize = ok r ∧ r.val = t.val % 4096 := by
  change ∃ r, UScalar.rem t 4096#usize = ok r ∧ _
  simp [UScalar.rem]
  simp only [UScalar.val,BitVec.toNat_umod]
  apply congrArg (fun n : Nat => t.bv.toNat % n)
  change (BitVec.ofNat System.Platform.numBits 4096).toNat = 4096
  rcases System.Platform.numBits_eq with e|e <;> rw [e] <;> rfl

theorem pageLen (t i l : Std.Usize) :
    replica.valid_page_len t i l =
      ok (decide (i.val < (t.val+4095)/4096 ∧ l.val = pageSize t.val i.val)) := by
  obtain ⟨q,hq,vq⟩ := UScalar.div_spec t (y := 4096#usize) (by simp)
  obtain ⟨r,hr,vr⟩ := modPage t
  simp at vq vr
  simp only [replica.valid_page_len,hq,hr,bind_ok,bne_iff_ne,ne_eq,sameSize]
  split_ifs <;> apply congrArg Result.ok <;> apply Bool.eq_iff_iff.mpr <;> simp_all <;> unfold pageSize <;> omega

variable {α : Type}
theorem prefixLen (total : Nat) (pages : List (List α))
    (hlen : ∀ i (h : i < pages.length), pages[i].length = pageSize total i) :
    ∀ i, i ≤ pages.length →
      ((pages.take i).map List.length).sum = min total (i*4096) := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro h
    have hi : i < pages.length := by omega
    rw [List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append,
        ih (by omega)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
               Nat.add_zero, hlen i hi, pageSize]
    omega

theorem flatten_drop_take : ∀ (L : List (List α)) (i : Nat) (h : i < L.length),
    (L.flatten.drop ((L.take i).map List.length).sum).take L[i].length = L[i]
  | _ :: _, 0, _ => by simp
  | l :: L, i+1, h => by
    have := flatten_drop_take L i (by simpa using h)
    simpa [List.drop_append] using this

theorem pageExtract (total : Nat) (pages : List (List α))
    (hn : pages.length = (total+4095)/4096)
    (hlen : ∀ i (h : i < pages.length), pages[i].length = pageSize total i)
    (i : Nat) (h : i < pages.length) :
    (pages.flatten.drop (i*4096)).take (pageSize total i) = pages[i] := by
  have hp := prefixLen total pages hlen i (by omega)
  have ho := pageOffset total i (by omega)
  have := flatten_drop_take pages i h
  rw [hp, hlen i h] at this
  rwa [show min total (i*4096) = i*4096 by omega] at this

theorem finalGate (total : Nat) (pages : List (List α))
    (hn : pages.length = (total+4095)/4096)
    (hlen : ∀ i (h : i < pages.length), pages[i].length = pageSize total i) :
    pages.flatten.length = total := by
  have := prefixLen total pages hlen pages.length (Nat.le_refl _)
  rw [List.take_length] at this
  rw [List.length_flatten, this, hn]; omega

/-- Layout validation implies exact byte offsets and the final length check. -/
theorem pageReassembly (total count : Std.Usize) (pages : List (List α))
    (counted : replica.valid_page_count total count = ok true)
    (size : count.val = pages.length)
    (checked : ∀ i (hi : i < pages.length), ∃ j len : Std.Usize,
      j.val = i ∧ len.val = pages[i].length ∧ replica.valid_page_len total j len = ok true) :
    pages.flatten.length = total.val ∧
    (∀ actual : Std.Usize, actual.val = pages.flatten.length →
      replica.final_len actual total = ok true) ∧
    ∀ i (hi : i < pages.length), i * 4096 < total.val ∧
      (pages.flatten.drop (i*4096)).take (pageSize total.val i) = pages[i] := by
  rw [pageCount,Result.ok.injEq,decide_eq_true_eq,size] at counted
  have lengths : ∀ i (hi : i < pages.length), pages[i].length = pageSize total.val i := by
    intro i hi
    obtain ⟨j,len,hj,hl,gate⟩ := checked i hi
    rw [pageLen,Result.ok.injEq,decide_eq_true_eq,hj,hl] at gate
    exact gate.2
  have length := finalGate _ _ counted lengths
  exact ⟨length,fun _ eq => (finalLen _ _).mpr (eq.trans length),
    fun i hi => ⟨(pageOffset _ i (hi.trans_eq counted)).1,pageExtract _ _ counted lengths i hi⟩⟩

/-- Every accepted page comes from its own indexed vote and resets its
    margins. The body at that index is recovered by slicing the image. -/
theorem pageLoad (a : Inputs) (head : Word) (hs : List Header) (total count : Size)
    (size : count.val = hs.length)
    (counted : replica.valid_page_count total count = ok true)
    (each : ∀ i (hi : i < hs.length), ∃ b : Buffer, sizedRead a head i hs[i] b ∧
      replica.valid_base hs[i].left hs[i].right = ok true ∧
      ∃ j : Size, j.val = i ∧ replica.valid_page_len total j b.len = ok true) :
    ∃ bs : List Buffer, loadAll (checkedRead head (readFrame a)) 0 hs = some bs ∧
      (bs.map (fun b : Buffer => b.val)).flatten.length = total.val ∧
      ∀ i (hi : i < hs.length), ∃ b, sizedRead a head i hs[i] b ∧
        (∀ seed, splice seed (attach hs[i] b) = b.val) ∧
        ((bs.map (fun b : Buffer => b.val)).flatten.drop (i*4096)).take (pageSize total.val i) = b.val := by
  let pick (i : Fin hs.length) := Classical.choose (each i.val i.isLt)
  let bs := List.ofFn pick
  have len : bs.length = hs.length := by simp [bs]
  have load := taggedLoad a head hs bs count size len.symm (by
    intro i hi bi
    simp only [bs,List.getElem_ofFn]
    exact (sizedReadIff _ _ _ _ _).mp (Classical.choose_spec (each i hi)).1)
  have check : ∀ i (hi : i < (bs.map (fun b : Buffer => b.val)).length), ∃ j l : Size,
      j.val = i ∧ l.val = (bs.map (fun b : Buffer => b.val))[i].length ∧
      replica.valid_page_len total j l = ok true := by
    intro i hi
    have bound : i < hs.length := by simpa [len] using hi
    obtain ⟨j,hj,gate⟩ := (Classical.choose_spec (each i bound)).2.2
    refine ⟨j,(pick ⟨i,bound⟩).len,hj,?_,gate⟩
    simp [bs]
  obtain ⟨length,_,slice⟩ := pageReassembly total count (bs.map (fun b : Buffer => b.val)) counted
    (by simp [len,size]) check
  refine ⟨bs,load,length,?_⟩
  intro i hi
  obtain ⟨read,base,_⟩ := Classical.choose_spec (each i hi)
  refine ⟨pick ⟨i,hi⟩,read,baseReset _ _ base,?_⟩
  have cut := (slice i (by simp [len,hi])).2
  simpa [bs] using cut

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaStorage
