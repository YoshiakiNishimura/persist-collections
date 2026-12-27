import ReplicaEditFailure

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage ReplicaName ReplicaNamespace
open scoped Classical
noncomputable section
open ByteWrite (Events)
open ReplicaAdapter ReplicaPipeline
open Adaptive.TypedGraph
open ReplicationUnits (Data Edit Votes)
open ReplicationUnits (literal header)
open Planner.Folding (source)

abbrev EmitItem (B : Type) := Std.Usize × Std.Usize × B
abbrev EditStep (B S E : Type) :=
  S → EmitItem B → core.result.Result Unit E × S

variable {B S E : Type}

def editSink (step : EditStep B S E) : replica.EditSink S B E where
  emit s l r b := ok (step s (l,r,b))

def sequenceEdits (step : EditStep B S E) (s : S) :
    List (EmitItem B) → core.result.Result Unit E × S
  | [] => (.Ok (),s)
  | x::xs => match step s x with
    | (.Err e,t) => (.Err e,t)
    | (.Ok _,t) => sequenceEdits step t xs

theorem emitEdits (step : EditStep B S E) (s : S) (xs : List (EmitItem B)) :
    replica.emit_edits source (editSink step) xs s = ok (sequenceEdits step s xs) := by
  unfold replica.emit_edits
  induction xs generalizing s with
  | nil =>
    unfold replica.emit_edits_loop
    rw [loop]
    simp [replica.emit_edits_loop.body,source,sequenceEdits]
  | cons x xs ih =>
    unfold replica.emit_edits_loop
    rw [loop]
    obtain ⟨l,r,b⟩ := x
    cases eq : step s (l,r,b) with
    | mk result next =>
      cases result with
      | Err err =>
        have stop : replica.emit_edits_loop.body source (editSink step) ((l,r,b)::xs) s =
            ok (ControlFlow.done (.Err err,next)) := by
          simp [replica.emit_edits_loop.body,source,editSink,eq]
        simp [stop,sequenceEdits,eq]
      | Ok _ =>
        have more : replica.emit_edits_loop.body source (editSink step) ((l,r,b)::xs) s =
            ok (ControlFlow.cont (xs,next)) := by
          simp [replica.emit_edits_loop.body,source,editSink,eq]
        simp only [more,bind_ok,sequenceEdits,eq]
        exact ih next

theorem editFailurePrefix (step : EditStep B S E) (xs : List (EmitItem B))
    (s t : S) (err : E) (failed : sequenceEdits step s xs = (.Err err,t)) :
    ∃ pre x post u, xs = pre ++ x::post ∧ sequenceEdits step s pre = (.Ok (),u) ∧
      step u x = (.Err err,t) := by
  induction xs generalizing s with
  | nil => simp [sequenceEdits] at failed
  | cons x xs ih =>
    obtain ⟨r,u,eq⟩ : ∃ r u, step s x = (r,u) := ⟨_,_,rfl⟩
    cases r with
    | Err e =>
      simp [sequenceEdits,eq] at failed
      exact ⟨[],x,xs,s,rfl,rfl,by rw [eq,failed.1,failed.2]⟩
    | Ok _ =>
      simp only [sequenceEdits,eq] at failed
      obtain ⟨pre,y,post,v,split,good,bad⟩ := ih u failed
      exact ⟨x::pre,y,post,v,by rw [split]; rfl,by simp [sequenceEdits,eq,good],bad⟩

abbrev DiskEdit := EmitItem Buffer

def toEdit (x : DiskEdit) : Edit := ⟨x.1.val,x.2.1.val,raw x.2.2.val⟩

theorem representEdits {a : Data} {es : List Edit} (bound : a.length ≤ Usize.max)
    (legal : Legal a es) (fits : Fits a es) :
    ∃ xs : List DiskEdit, xs.map toEdit = es := by
  induction es generalizing a with
  | nil => exact ⟨[],rfl⟩
  | cons e es ih =>
    have le : e.left + e.right ≤ a.length := legal.1
    let l : Size := UScalar.ofNatCore e.left (by scalar_tac)
    let r : Size := UScalar.ofNatCore e.right (by scalar_tac)
    have fit := payloadBound fits e (by simp)
    obtain ⟨xs,eq⟩ := ih (fits.1.trans (Nat.div_le_self _ _)) legal.2 fits.2
    exact ⟨(l,r,asBlock e.body fit)::xs,by
      simp [toEdit,l,r,asBlockRaw,eq,UScalar.ofNatCore_val_eq]⟩

def recordEdit (d : Storage) (os : List Word) : EditStep Buffer (List Part) Unit :=
  fun seen x =>
    let row := os[seen.length]?.bind fun origin =>
      writeRecord d seen.length origin (toEdit x).body
    match row with
    | none => (.Err (),seen)
    | some r => (.Ok (),seen ++ [r])

def completedRows : Status × List Part → Option (List Part)
  | (.Ok _,rs) => some rs
  | (.Err _,_) => none

theorem recordSequence (d : Storage) (os : List Word) (xs : List DiskEdit)
    (seen : List Part) (size : os.length = seen.length + xs.length) :
    completedRows (sequenceEdits (recordEdit d os) seen xs) =
      (writeEdits d seen.length (os.drop seen.length) (xs.map toEdit)).map (seen ++ ·) := by
  induction xs generalizing seen with
  | nil =>
    have drop : os.drop seen.length = [] := List.drop_eq_nil_of_le (by simpa using size.le)
    simp [drop,sequenceEdits,completedRows,writeEdits]
  | cons x xs ih =>
    have lt : seen.length < os.length := by simp at size; omega
    let o := os[seen.length]
    have get : os[seen.length]? = some o := List.getElem?_eq_getElem lt
    have split : os.drop seen.length = o :: os.drop (seen.length+1) := List.drop_eq_getElem_cons lt
    rw [sequenceEdits,split,List.map_cons,writeEdits]
    cases w : writeRecord d seen.length o (toEdit x).body with
    | none =>
      have stop : recordEdit d os seen x = (.Err (),seen) := by simp [recordEdit,get,w]
      rw [stop]
      rfl
    | some r =>
      have more : recordEdit d os seen x = (.Ok (),seen ++ [r]) := by simp [recordEdit,get,w]
      have tail := ih (seen ++ [r]) (by simp at size ⊢; omega)
      simp only [List.length_append,List.length_cons,List.length_nil,zero_add] at tail
      simp only [more,tail,Option.bind_eq_bind,Option.bind_some]
      cases writeEdits d (seen.length+1) (os.drop (seen.length+1)) (xs.map toEdit) <;> simp

theorem loopBridge {diff head s os} (writer : Writer diff head s os)
    (d : Storage) (xs : List DiskEdit) (items : xs.map toEdit = entries s) :
    ∃ result, replica.emit_edits source (editSink (recordEdit d os)) xs [] = ok result ∧
      completedRows result = writeEdits d 0 os (entries s) := by
  have size := (writerInvariant writer).2.1
  rw [← items,List.length_map] at size
  refine ⟨_,emitEdits _ _ _,?_⟩
  simpa [items] using recordSequence d os xs [] (by simpa using size)

theorem inputExists {diff head s os} (writer : Writer diff head s os) :
    ∃ xs : List DiskEdit, xs.map toEdit = entries s ∧
      xs.length ≤ (if diff then 2 else 33) := by
  obtain ⟨hist,_,_,fits⟩ := writerInvariant writer
  obtain ⟨correct,legal⟩ := timelineOk hist
  obtain ⟨xs,items⟩ := representEdits (by simp) legal fits
  exact ⟨xs,items,by simpa [← items] using correct.1⟩

theorem emittedEdits {diff head s os} (writer : Writer diff head s os)
    (d : Storage) (xs : List DiskEdit) (items : xs.map toEdit = entries s) (rs : List Part) :
    replica.emit_edits source (editSink (recordEdit d os)) xs [] = ok (.Ok (),rs) ↔
      writeEdits d 0 os (entries s) = some rs := by
  obtain ⟨⟨r,seen⟩,exec,eq⟩ := loopBridge writer d xs items
  rw [exec,← eq,Result.ok.injEq]
  cases r <;> simp [completedRows]

theorem failedEdits {diff head s os} (writer : Writer diff head s os)
    (d : Storage) (xs : List DiskEdit) (items : xs.map toEdit = entries s) :
    writeEdits d 0 os (entries s) = none ↔
      ∃ pre x post seen,
        xs = pre ++ x::post ∧
        replica.emit_edits source (editSink (recordEdit d os)) pre [] = ok (.Ok (),seen) ∧
        recordEdit d os seen x = (.Err (),seen) ∧
        replica.emit_edits source (editSink (recordEdit d os)) xs [] = ok (.Err (),seen) := by
  obtain ⟨⟨r,rs⟩,exec,eq⟩ := loopBridge writer d xs items
  rw [← eq]
  constructor
  · intro failed
    cases r with
    | Ok _ => contradiction
    | Err err =>
      cases err
      have run := exec
      rw [emitEdits,Result.ok.injEq] at run
      obtain ⟨pre,x,post,seen,split,okPre,bad⟩ := editFailurePrefix _ _ _ _ _ run
      have same : seen = rs := by
        simp only [recordEdit] at bad
        split at bad <;> simp at bad
        exact bad
      subst rs
      exact ⟨pre,x,post,seen,split,by rw [emitEdits,okPre],bad,exec⟩
  · rintro ⟨_,_,_,seen,_,_,_,failed⟩
    rw [exec,Result.ok.injEq,Prod.mk.injEq] at failed
    rw [failed.1]; rfl

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
