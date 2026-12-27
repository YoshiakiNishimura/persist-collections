import ReplicaEmit

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage ReplicaName ReplicaNamespace
open scoped Classical
noncomputable section
open ByteWrite (Events)
open ReplicaAdapter ReplicaPipeline
open Adaptive.TypedGraph
open ReplicationUnits (Data Edit Votes)
open ReplicationUnits (literal header)

def rustEdit (old next : Buffer) : Result (Option Edit) := do
  let (l,r) ← replica.edges old next
  let range ← replica.bounds old.len next.len l r
  ok (range.map fun p => ⟨l.val,r.val,raw ((next.val.take p.2.val).drop p.1.val)⟩)

theorem editSplice (old next : Buffer) :
    ∃ e, rustEdit old next = ok (some e) ∧
      e.left + e.right ≤ old.val.length ∧
      ReplicationUnits.splice (raw old.val) e = raw next.val := by
  obtain ⟨l,r,z,a,b,bounds,_,_,_,_,limit,_,eq⟩ :=
    ReplicaAdapter.edit old.val next.val old.len next.len rfl rfl
  have run := ReplicaAdapter.edges old next a b
  refine ⟨⟨l.val,r.val,raw ((next.val.take z.val).drop l.val)⟩,?_,limit,?_⟩
  · simp [rustEdit,run,bounds]
  · simpa [ReplicationUnits.splice,raw] using congrArg raw eq

structure ChainImage where
  base : Buffer
  edits : List Edit
  current : Buffer

def entries (s : ChainImage) := literal (raw s.base.val) :: s.edits

def single (b : Buffer) : ChainImage := ⟨b,[],b⟩

def retainedEdits (s : ChainImage) :=
  List.zipWith ReplicationUnits.join ((entries s).map header) ((entries s).map Edit.body)

def advance (diff : Bool) (s : ChainImage) (next : Buffer) : Result (Option ChainImage) :=
  if diff then
    if s.base.val = [] then ok (some (single next))
    else do
      let d ← rustEdit s.base next
      ok (d.map fun e => ⟨s.base,[e],next⟩)
  else if (entries s).length ≤ 32 then do
    let d ← rustEdit s.current next
    ok (d.map fun e => ⟨s.base,(retainedEdits s).tail ++ [e],next⟩)
  else ok (some (single next))

def Correct (diff : Bool) (s : ChainImage) :=
  (entries s).length ≤ (if diff then 2 else 33) ∧
  (entries s).foldl ReplicationUnits.splice [] = raw s.current.val

theorem singleOk (diff : Bool) (b : Buffer) : Correct diff (single b) := by
  cases diff <;> simp [Correct,single,entries,literal,ReplicationUnits.splice]

def Legal (old : Data) (es : List Edit) : Prop :=
  match es with
  | [] => True
  | e::rest => e.left + e.right ≤ old.length ∧ Legal (ReplicationUnits.splice old e) rest

theorem legalAppend (es : List Edit) (old : Data) (e : Edit) (h : Legal old es)
    (le : e.left + e.right ≤ (es.foldl ReplicationUnits.splice old).length) :
    Legal old (es ++ [e]) := by
  induction es generalizing old with
  | nil => exact ⟨le,trivial⟩
  | cons x xs ih => exact ⟨h.1,ih _ h.2 le⟩

theorem singleLegal (b : Buffer) : Legal [] (entries (single b)) := ⟨le_refl _,trivial⟩

theorem advanceOk (diff : Bool) (s : ChainImage) (next : Buffer) (h : Correct diff s) (valid : Legal [] (entries s)) :
    ∃ t, advance diff s next = ok (some t) ∧ t.current = next ∧ Correct diff t ∧ Legal [] (entries t) := by
  cases diff with
  | true =>
    by_cases empty : s.base.val = []
    · exact ⟨single next,by simp [advance,empty],rfl,singleOk _ _,singleLegal _⟩
    obtain ⟨e,run,le,eq⟩ := editSplice s.base next
    refine ⟨⟨s.base,[e],next⟩,by simp [advance,empty,run],rfl,?_,?_⟩
    have lit (x : Data) : ReplicationUnits.splice [] (literal x) = x := by
      simp [ReplicationUnits.splice,literal]
    · simp [Correct,entries,lit,eq]
    · have lit : ReplicationUnits.splice [] (literal (raw s.base.val)) = raw s.base.val := by simp [ReplicationUnits.splice,literal]
      exact ⟨le_refl _,by rw [lit]; exact ⟨by simpa [raw] using le,trivial⟩⟩
  | false =>
    by_cases room : (entries s).length ≤ 32
    · obtain ⟨e,run,le,eq⟩ := editSplice s.current next
      refine ⟨⟨s.base,s.edits ++ [e],next⟩,?_,rfl,?_,?_⟩
      · have keep : retainedEdits s = entries s := ReplicationUnits.combine _
        simp only [advance, Bool.false_eq_true, ↓reduceIte, room, run, bind_ok,Option.map_some,keep]
        rfl
      · change (entries s ++ [e]).length ≤ 33 ∧
          (entries s ++ [e]).foldl ReplicationUnits.splice [] = raw next.val
        exact ⟨by simp; omega,by rw [List.foldl_append,h.2,List.foldl_cons,List.foldl_nil,eq]⟩
      · exact legalAppend (entries s) [] e valid (by rw [h.2]; simpa [raw] using le)
    · exact ⟨single next,by simp [advance,room],rfl,singleOk _ _,singleLegal _⟩

inductive Timeline (diff : Bool) : ChainImage → Prop where
  | start (b : Buffer) : Timeline diff (single b)
  | step {s t} (prior : Timeline diff s) (next : Buffer)
      (run : advance diff s next = ok (some t)) : Timeline diff t

theorem timelineOk {diff s} (history : Timeline diff s) :
    Correct diff s ∧ Legal [] (entries s) := by
  induction history with
  | start b => exact ⟨singleOk _ _,singleLegal _⟩
  | step _ next run ih =>
    obtain ⟨t,exec,_,ok⟩ := advanceOk _ _ next ih.1 ih.2
    rw [run,Result.ok.injEq,Option.some.injEq] at exec
    exact exec.symm ▸ ok

theorem timelineCount {diff s} (history : Timeline diff s) (n : Size)
    (count : n.val = (entries s).length) : replica.replay_count n diff = ok true := by
  apply (countSpec _ _).mpr
  rw [count]
  exact ⟨by simp [entries],(timelineOk history).1.1⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
