import ReplicaDigest

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage ReplicaName ReplicaNamespace
open scoped Classical
noncomputable section
open ByteWrite (Events)
open ReplicaAdapter ReplicaPipeline

def Staged (f : PairDigest) (pre body : Buffer) (out : List Std.U8) : Prop :=
  ∃ a es rest, replica.seal_trailer pairAdapter f pre body = ok a ∧
    replica.stage_slot (slot true true) (es,[]) pre body (Array.to_slice a) =
      ok (true,rest,out)

theorem stagedWire {f : PairDigest} {pre body : Buffer} {out : List Std.U8}
    (h : Staged f pre body out) : raw out = wire f (raw pre.val) (raw body.val) := by
  obtain ⟨a,es,rest,tr,run⟩ := h
  obtain ⟨b,enc,bytes⟩ := trailerSpec (f (raw pre.val) (raw body.val))
  simp only [replica.seal_trailer,pairAdapter,bind_ok,enc,Result.ok.injEq] at tr
  subst b
  obtain ⟨done,r,o,eq,post⟩ := slotSpec true true es pre body (Array.to_slice a)
  rw [run] at eq
  simp only [Result.ok.injEq,Prod.mk.injEq] at eq
  rcases eq with ⟨rfl,rfl,rfl⟩
  simp at post
  rw [post,wire,← bytes]
  simp [raw]

inductive Published (f : PairDigest) (pre body : Buffer) (len : Word) :
    List ReplicaSize.Row → Nat → Prop where
  | nil : Published f pre body len [] 0
  | intact {rows k} (v : alloc.vec.Vec Std.U8) (write : Staged f pre body v.val)
      (size : len.val = v.val.length) (tail : Published f pre body len rows k) :
      Published f pre body len ((some len,some v)::rows) k
  | damaged {rows k} (row : ReplicaSize.Row) (tail : Published f pre body len rows k) :
      Published f pre body len (row::rows) (k+1)

theorem surviving {f : PairDigest} {pre body : Buffer} {len : Word} {rows k}
    (h : Published f pre body len rows k) :
    rows.length ≤ k + ((rows.map (ReplicaSize.gated len)).map value).count
      (some (wire f (raw pre.val) (raw body.val))) := by
  induction h with
  | nil => simp
  | intact v write size tail ih =>
    simp only [List.length_cons,List.map_cons,List.count_cons]
    have same : value (ReplicaSize.gated len (some len,some v)) =
        some (wire f (raw pre.val) (raw body.val)) := by
      simp [value,ReplicaSize.gated,stagedWire write]
    rw [same]
    simp only [beq_self_eq_true, ↓reduceIte]
    omega
  | damaged row tail ih =>
    simp only [List.length_cons,List.map_cons,List.count_cons]
    split <;> omega

theorem publishedSize {f : PairDigest} {pre body : Buffer} {len : Word} {rows k}
    (h : Published f pre body len rows k) (budget : k < rows.length) :
    ∃ expected : Size, len.val = expected.val ∧
      (wire f (raw pre.val) (raw body.val)).length = expected.val := by
  induction h with
  | nil => simp at budget
  | damaged row tail ih => exact ih (by simpa using budget)
  | intact v write size tail ih =>
    have bound := v.property
    refine ⟨UScalar.ofNatCore v.val.length (by scalar_tac),size,?_⟩
    rw [← stagedWire write]
    simp [raw,UScalar.ofNatCore_val_eq]

theorem publishedVote {n : Nat} {xs : List Gen} (live : Live n xs)
    (g : Gen) (hg : g ∈ xs) (f : PairDigest) (pre body : Buffer)
    (named : raw pre.val = name g) (len : Word) (rows : List ReplicaSize.Row)
    (k : Nat) (published : Published f pre body len rows k)
    (configured : rows.length = (width g.2.1).val) (budget : 2*k < rows.length) :
    ∃ (sizes : ReplicaSize.Slots) (slots : Slots) (expected : Size),
      sizes.val = rows.map Prod.fst ∧ slots.val = rows.map (ReplicaSize.gated len) ∧
      len.val = expected.val ∧ replica.majority_size sizes g.2.1 = ok (some len) ∧
      let s := exactSlots expected slots
      ∃ idx bytes out, replica.majority s g.2.1 = ok idx ∧ picked s idx = some bytes ∧
        replica.open_sealed pairAdapter f bytes pre = ok (some out) ∧ raw out.val = raw body.val := by
  obtain ⟨expected,size,length⟩ := publishedSize published (by omega)
  have bound : rows.length ≤ Usize.max := by rw [configured]; scalar_tac
  let sizes := Slice.from (rows.map Prod.fst) (by simpa using bound)
  let slots := Slice.from (rows.map (ReplicaSize.gated len)) (by simpa using bound)
  have count := surviving published
  rw [named] at length count
  obtain ⟨first,idx,bytes,vote,pick,opened,_⟩ :=
    pairVote live g g hg hg f (raw body.val) pre named sizes slots rows len expected
      (by simp [sizes]) (by simp [slots]) configured size length (by omega)
  obtain ⟨out,read,payload⟩ := opened rfl
  exact ⟨sizes,slots,expected,by simp [sizes],by simp [slots],size,first,idx,bytes,out,vote,pick,read,payload⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
