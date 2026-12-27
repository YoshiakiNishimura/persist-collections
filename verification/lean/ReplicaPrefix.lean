import ReplicaReuseGuard
namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage
open Adaptive.TypedGraph
open ReplicationUnits (Edit Data literal header)
open Planner.Folding (source)
open scoped Classical
noncomputable section
open ReplicaAdapter ReplicaPipeline ReplicaName ReplicaNamespace

variable (d : Storage) (fresh : Word) (p : PriorImage) (os : List Word)

def atEdit (n : Nat) (x : DiskEdit) :=
  writeRecord d n (guardedOrigin p os fresh n x) (toEdit x).body

def PrefixRows (n : Nat) (xs : List DiskEdit) (rows : List Part) : Prop :=
  rows.length = xs.length ∧ ∀ j x, xs[j]? = some x →
    ∃ r, rows[j]? = some r ∧ atEdit d fresh p os (n+j) x = some r

theorem prependRows {n x xs r rows}
    (one : atEdit d fresh p os n x = some r)
    (tail : PrefixRows d fresh p os (n+1) xs rows) :
    PrefixRows d fresh p os n (x::xs) (r::rows) := by
  refine ⟨by simp [tail.1],?_⟩
  intro j y hy
  cases j with
  | zero =>
    simp at hy
    subst y
    exact ⟨r,rfl,one⟩
  | succ j =>
    simp only [List.getElem?_cons_succ] at hy ⊢
    rw [show n+j.succ = n+1+j by omega]
    exact tail.2 j y hy

def PrefixResult (seen : List Part) (xs : List DiskEdit) :
    core.result.Result Unit Unit × List Part → Prop
  | (.Ok (),out) => ∃ rows, out = seen ++ rows ∧ PrefixRows d fresh p os seen.length xs rows
  | (.Err (),out) => ∃ pre x post rows, xs = pre ++ x::post ∧ out = seen ++ rows ∧
      PrefixRows d fresh p os seen.length pre rows ∧
      atEdit d fresh p os (seen.length + pre.length) x = none

theorem prefixRun (xs : List DiskEdit) (seen : List Part) :
    PrefixResult d fresh p os seen xs
      (sequenceEdits (guardedStep d fresh p os) seen xs) := by
  induction xs generalizing seen with
  | nil => exact ⟨[],by simp,by simp [PrefixRows]⟩
  | cons x xs ih =>
    rw [sequenceEdits]
    cases h : atEdit d fresh p os seen.length x with
    | none =>
      unfold atEdit at h
      simp only [guardedStep,h,PrefixResult]
      exact ⟨[],x,xs,[],rfl,by simp,by simp [PrefixRows],h⟩
    | some r =>
      have next := ih (seen ++ [r])
      have write := h
      unfold atEdit at write
      simp only [guardedStep,write]
      generalize sequenceEdits (guardedStep d fresh p os) (seen ++ [r]) xs = z at next ⊢
      obtain ⟨result,out⟩ := z
      cases result with
      | Ok =>
        obtain ⟨rows,eq,tail⟩ := next
        simp only [List.length_append,List.length_singleton] at tail
        exact ⟨r::rows,by simp [eq],prependRows d fresh p os h tail⟩
      | Err =>
        obtain ⟨pre,y,post,rows,eq,result,tail,fail⟩ := next
        simp only [List.length_append,List.length_singleton] at tail fail
        refine ⟨x::pre,y,post,r::rows,by simp [eq],by simp [result],
          prependRows d fresh p os h tail,?_⟩
        rw [show seen.length + (x::pre).length = seen.length+1+pre.length by simp; omega]
        exact fail

theorem extractedPrefix (seen : List Part) (xs : List DiskEdit) {result out}
    (exec : replica.emit_edits source (editSink (guardedStep d fresh p os)) xs seen =
      ok (result,out)) : PrefixResult d fresh p os seen xs (result,out) := by
  rw [emitEdits,Result.ok.injEq] at exec
  rw [← exec]
  exact prefixRun d fresh p os xs seen

theorem stoppedAt (seen : List Part) (xs : List DiskEdit) {out}
    (exec : replica.emit_edits source (editSink (guardedStep d fresh p os)) xs seen =
      ok (.Err (),out)) :
    ∃ pre x post rows, xs = pre ++ x::post ∧ out = seen ++ rows ∧
      PrefixRows d fresh p os seen.length pre rows ∧
      out.length = seen.length + pre.length ∧
      probe p out.length x = ok (decide ((retained p)[out.length]? = some (toEdit x))) ∧
      ∀ (hn : out.length < 2^UScalarTy.Usize.numBits) (hx : (toEdit x).body.length ≤ vecLimit),
        let frame := asFrame (guardedOrigin p os fresh out.length x)
          (UScalar.ofNatCore out.length hn) (toEdit x).body hx
        replica.emit_slots (unitSink (d.attempts out.length) frame) () d.five = ok (.Err (),()) := by
  obtain ⟨pre,x,post,rows,split,eq,completed,fail⟩ := extractedPrefix d fresh p os seen xs exec
  have size : out.length = seen.length + pre.length := by rw [eq,List.length_append,completed.1]
  refine ⟨pre,x,post,rows,split,eq,completed,size,probeSpec _ _ _,?_⟩
  intro hn hx frame
  rw [← size] at fail
  simp only [atEdit,writeRecord,dite_eq_left hn,dite_eq_left hx] at fail
  have bad : replica.emit_slots (unitSink (d.attempts out.length) frame) () d.five ≠
      ok (.Ok (),()) := by
    intro good
    unfold frame at good
    rw [ite_eq_left good] at fail
    contradiction
  rw [slotsSpec _ (fun j => acceptedSlot (d.attempts out.length j) frame) (unitSpec _ _)] at bad ⊢
  unfold status at *
  split at bad
  · contradiction
  · rename_i h
    rw [ite_eq_right h]

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
