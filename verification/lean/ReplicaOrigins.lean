import ReplicaHistoryCTL

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage ReplicaName ReplicaNamespace
open scoped Classical
noncomputable section
open ByteWrite (Events)
open ReplicaAdapter ReplicaPipeline
open Adaptive.TypedGraph
open ReplicationUnits (Data Edit Votes)
open ReplicationUnits (literal header)

/-- At most the final emitted entry differs from a prefix of the prior image.
    This covers log append, differential replacement and singleton reset. -/
theorem prefixShape {diff s b t} (run : advance diff s b = ok (some t)) :
    ∃ pre tail e, entries s = pre ++ tail ∧ entries t = pre ++ [e] := by
  have reset : t = single b → ∃ pre tail e, entries s = pre ++ tail ∧ entries t = pre ++ [e] :=
    fun eq => ⟨[],entries s,literal (raw b.val),rfl,by rw [eq]; rfl⟩
  cases diff with
  | false =>
    by_cases room : (entries s).length ≤ 32
    · obtain ⟨e,exec,_,_⟩ := editSplice s.current b
      have keep : retainedEdits s = entries s := ReplicationUnits.combine _
      simp only [advance,Bool.false_eq_true,↓reduceIte,room,exec,bind_ok,Option.map_some,
        keep,Result.ok.injEq,Option.some.injEq] at run
      subst t
      exact ⟨entries s,[],e,(List.append_nil _).symm,rfl⟩
    · exact reset (by simpa [advance,room,eq_comm] using run)
  | true =>
    by_cases empty : s.base.val = []
    · exact reset (by simpa [advance,empty,eq_comm] using run)
    obtain ⟨e,exec,_,_⟩ := editSplice s.base b
    simp [advance,empty,exec] at run
    subst t
    exact ⟨[literal (raw s.base.val)],s.edits,e,rfl,rfl⟩

def origins (fresh : Word) : List Edit → List Word → List Edit → List Word
  | _, _, [] => []
  | old::xs, o::os, e::es =>
    (if old = e then o else fresh) :: origins fresh xs os es
  | _, _, _::es => fresh :: origins fresh [] [] es

theorem originsLength (fresh : Word) (xs : List Edit) (os : List Word) (ys : List Edit) :
    (origins fresh xs os ys).length = ys.length := by
  induction ys generalizing xs os with
  | nil => rfl
  | cons y ys ih => cases xs <;> cases os <;> simp [origins,ih]

theorem prefixOrder {old fresh : Word} (inc : old.val < fresh.val) (prior : Word)
    (le : prior.val ≤ old.val) (pre tail : List Edit) (e : Edit) (os : List Word)
    (size : os.length = (pre ++ tail).length) (ordered : Ordered old prior os) :
    Ordered fresh prior (origins fresh (pre ++ tail) os (pre ++ [e])) := by
  induction pre generalizing prior os with
  | nil =>
    have gt := Nat.lt_of_le_of_lt le inc
    cases tail with
    | nil => cases os <;> simp [origins,Ordered,gt]
    | cons x xs =>
      cases os with
      | nil => simp at size
      | cons o os =>
        have a : prior.val < o.val := ordered.1
        have b : o.val ≤ fresh.val := Nat.le_trans ordered.2.1 inc.le
        by_cases eq : x = e <;> simp [origins,Ordered,eq,a,b,gt]
  | cons x xs ih =>
    cases os with
    | nil => simp at size
    | cons o os =>
      simp only [List.cons_append,origins,ite_true]
      exact ⟨ordered.1,Nat.le_trans ordered.2.1 inc.le,
        ih o ordered.2.1 os (by simpa using size) ordered.2.2⟩

theorem prefixFits (pre tail : List Edit) (e : Edit) (a : Data)
    (fits : Fits a (pre ++ tail))
    (last : ((pre ++ [e]).foldl ReplicationUnits.splice a).length ≤ vecLimit) :
    Fits a (pre ++ [e]) := by
  induction pre generalizing a with
  | nil => exact ⟨last,trivial⟩
  | cons x xs ih => exact ⟨fits.1,ih _ fits.2 last⟩

inductive Writer (diff : Bool) : Word → ChainImage → List Word → Prop where
  | start (head : Word) (positive : 0 < head.val) (b : Buffer)
      (limit : b.val.length ≤ vecLimit) : Writer diff head (single b) [head]
  | step {old s os t} (prior : Writer diff old s os) (head : Word)
      (inc : old.val < head.val) (b : Buffer) (limit : b.val.length ≤ vecLimit)
      (run : advance diff s b = ok (some t)) :
      Writer diff head t (origins head (entries s) os (entries t))

theorem writerInvariant {diff head s os} (h : Writer diff head s os) :
    Timeline diff s ∧ os.length = (entries s).length ∧
    Ordered head 0#u64 os ∧ Fits [] (entries s) := by
  induction h with
  | start head positive b limit =>
    refine ⟨.start _,rfl,⟨positive,le_refl _,trivial⟩,?_,trivial⟩
    simpa [single,entries,ReplicationUnits.splice,literal,raw] using limit
  | @step old s os t prior head inc b limit run ih =>
    obtain ⟨pre,tail,e,prev,next⟩ := prefixShape run
    obtain ⟨hist,size,ordered,fits⟩ := ih
    have step := Timeline.step hist b run
    obtain ⟨u,exec,current,correct,_⟩ := advanceOk diff s b (timelineOk hist).1 (timelineOk hist).2
    rw [run,Result.ok.injEq,Option.some.injEq] at exec
    subst u
    refine ⟨step,originsLength _ _ _ _,?_,?_⟩
    · rw [prev,next]
      exact prefixOrder inc _ (by scalar_tac) pre tail e os (by rw [← prev,size]) ordered
    · rw [next]
      apply prefixFits pre tail e [] (by rw [← prev]; exact fits)
      rw [← next,correct.2,current]
      simpa [raw] using limit

theorem writerReplay {diff head s} {rs : List Part}
    (h : Writer diff head s (rs.map Part.origin))
    :
    Timeline diff s ∧ Fits (raw s.base.val) s.edits ∧ originChain head rs := by
  obtain ⟨hist,size,order,fits⟩ := writerInvariant h
  have tail := fits.2
  simp only [literal,ReplicationUnits.splice,List.take_zero,List.length_nil,
    Nat.sub_zero,List.drop_zero,List.append_nil,List.nil_append] at tail
  refine ⟨hist,tail,?_⟩
  cases rs with
  | nil => simp [entries] at size
  | cons r rest => exact order.2.2

open Planner.Folding (source)

theorem writerRead {diff head s five crc} {rs : List Part}
    (h : Writer diff head s (rs.map Part.origin))
    (files : Emissions head five crc 0 rs (entries s))
    {g : Replication.Group Summary (summary crc s)} (manifest : Concrete g) :
    ∃ (prior : Word) (ps : List Patch),
      prior :: ps.map Patch.origin = rs.map Part.origin ∧ ps.map projected = s.edits ∧
      replica.replay_edits source (ReplicaStorage.adapter (fun _ _ _ _ => true))
        (ps.map ReplicaStorage.encode) s.base prior head = ok (true,s.current) ∧
      ∀ allow b, replica.replay_edits source (ReplicaStorage.adapter allow)
        (ps.map ReplicaStorage.encode) s.base prior head = ok (true,b) →
        finalCheck crc b (summary crc s).total (summary crc s).sum = ok true ∧
        readChain manifest head five diff crc rs = ok (some (raw b.val)) := by
  obtain ⟨timeline,fits,order⟩ := writerReplay h
  exact readExtracted timeline (emittedParts files) fits order manifest

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
