import ReplicaDecodedInput
namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage
open Adaptive.TypedGraph
open ReplicationUnits (Edit Data literal header)
open Planner.Folding (source)
open scoped Classical
noncomputable section

def retained (prior : PriorImage) := (zipped prior.headers prior.blocks).map toEdit

def chooseOrigin (fresh : Word) (old : List Edit) (os : List Word) (n : Nat) (e : Edit) :=
  match old[n]?,os[n]? with
  | some prev, some o =>
    if prev.body = e.body ∧ prev.left = e.left ∧ prev.right = e.right then o else fresh
  | _, _ => fresh

theorem sameEdit (a b : Edit) :
    (a.body = b.body ∧ a.left = b.left ∧ a.right = b.right) ↔ a = b := by
  cases a; cases b
  simp only [Edit.mk.injEq]
  tauto

theorem atPosition (fresh : Word) (old : List Edit) (os : List Word)
    (size : old.length = os.length) (n : Nat) (e : Edit) (es : List Edit) :
    origins fresh (old.drop n) (os.drop n) (e::es) =
      chooseOrigin fresh old os n e ::
        origins fresh (old.drop (n+1)) (os.drop (n+1)) es := by
  unfold chooseOrigin
  rw [← List.head?_drop,← List.head?_drop,← List.drop_drop,← List.drop_drop]
  have eq : (old.drop n).length = (os.drop n).length := by simp [size]
  generalize old.drop n = prev at eq ⊢
  generalize os.drop n = slots at eq ⊢
  cases prev <;> cases slots <;> simp [origins,sameEdit] at eq ⊢

def positional (d : Storage) (fresh : Word) (old : List Edit) (os : List Word) :
    EditStep Buffer (List Part) Unit :=
  fun seen x =>
    let n := seen.length
    let o := chooseOrigin fresh old os n (toEdit x)
    match writeRecord d n o (toEdit x).body with
    | none => (.Err (),seen)
    | some r => (.Ok (),seen ++ [r])

theorem positionSequence (d : Storage) (fresh : Word) (old : List Edit) (os : List Word)
    (size : old.length = os.length) (xs : List DiskEdit) (seen : List Part) (targets : List Word)
    (tail : targets.drop seen.length =
      origins fresh (old.drop seen.length) (os.drop seen.length) (xs.map toEdit)) :
    sequenceEdits (positional d fresh old os) seen xs =
      sequenceEdits (recordEdit d targets) seen xs := by
  induction xs generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,atPosition _ _ _ size] at tail
    have idx := congrArg List.head? tail
    rw [List.head?_drop,List.head?_cons] at idx
    rw [sequenceEdits,sequenceEdits]
    have step : recordEdit d targets seen x = positional d fresh old os seen x := by
      simp [recordEdit,positional,idx]
      cases writeRecord d seen.length (chooseOrigin fresh old os seen.length (toEdit x)) (toEdit x).body <;> rfl
    rw [step]
    cases w : writeRecord d seen.length (chooseOrigin fresh old os seen.length (toEdit x)) (toEdit x).body with
    | none => simp [positional,w]
    | some r =>
      have next := ih (seen ++ [r]) (by
        simp only [List.length_append,List.length_cons,List.length_nil,zero_add]
        rw [← List.drop_drop,tail]; rfl)
      simpa only [positional,w] using next

theorem positionalEmission {diff head s os rs} {d : Storage} (writer : Writer diff head s os)
    (run : writeEdits d 0 os (entries s) = some rs)
    (live : SurvivingEdits d 0 os (entries s))
    {g : Replication.Group Summary (summary d.crc s)} (manifest : Concrete g)
    (fresh : Word) (inc : head.val < fresh.val) (next : Buffer)
    (limit : next.val.length ≤ vecLimit) (dest : Storage) :
    ∃ prior t xs, readPrior manifest head d rs = ok (some prior) ∧
      prior.headers.length = prior.blocks.length ∧ prior.blocks.length = rs.length ∧
      advance diff s next = ok (some t) ∧
      typedStage diff prior.headers prior.blocks prior.current next = ok (some xs) ∧
      let targets := origins fresh (entries s) os (entries t)
      let sink := editSink (positional dest fresh (retained prior) (rs.map Part.origin))
      Writer diff fresh t targets ∧
      replica.emit_edits source sink xs [] =
        replica.emit_edits source (editSink (recordEdit dest targets)) xs [] ∧
      ∀ rows, replica.emit_edits source sink xs [] = ok (.Ok (),rows) ↔
        writeEdits dest 0 targets (entries t) = some rows := by
  obtain ⟨prior,read,headers,blocks,current⟩ := readPriorSpec writer run live manifest
  obtain ⟨t,xs,adv,stage,items⟩ := writerSource writer prior.headers prior.blocks next headers blocks
  obtain ⟨count,orig⟩ := writeShape run
  have hs := congrArg List.length headers
  have bs := congrArg List.length blocks
  simp only [headerValues,bodyValues,List.length_map] at hs bs
  refine ⟨prior,t,xs,read,hs.trans bs.symm,bs.trans count.symm,adv,by rw [current,stage],?_⟩
  intro targets sink
  have previous : retained prior = entries s := by
    rw [retained,zipValues,headers,blocks,ReplicationUnits.combine]
  have step := Writer.step writer fresh inc next limit adv
  have eq : replica.emit_edits source sink xs [] =
      replica.emit_edits source (editSink (recordEdit dest targets)) xs [] := by
    unfold sink
    rw [previous,orig,emitEdits,emitEdits]
    exact congrArg Result.ok (positionSequence dest fresh (entries s) os
      (writerInvariant writer).2.1.symm xs [] targets (by simp [targets,items]))
  exact ⟨step,eq,fun rows => by rw [eq]; exact emittedEdits step dest xs items rows⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
