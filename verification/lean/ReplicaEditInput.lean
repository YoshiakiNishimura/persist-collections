import ReplicaEditLoop
namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage
open Adaptive.TypedGraph
open ReplicationUnits (Edit Data literal header)
open Planner.Folding (source)
open scoped Classical
noncomputable section

def typedLiteral (b : Buffer) : DiskEdit := (0#usize,0#usize,b)

def encodedDelta (base next : Buffer) : Result (Option DiskEdit) := do
  let (l,r) ← replica.edges base next
  let range ← replica.bounds base.len next.len l r
  ok (range.map fun p =>
    let bytes := (next.val.take p.2.val).drop p.1.val
    let bound : bytes.length ≤ Usize.max := by
      have limit := next.property
      simp only [bytes,List.length_drop,List.length_take]
      omega
    (l,r,Slice.from bytes bound))

theorem encodedSpec (base next : Buffer) :
    ∃ x, encodedDelta base next = ok (some x) ∧ rustEdit base next = ok (some (toEdit x)) := by
  obtain ⟨l,r,z,a,b,bounds,_⟩ := ReplicaAdapter.edit base.val next.val base.len next.len rfl rfl
  have edges := ReplicaAdapter.edges base next a b
  simp [encodedDelta,rustEdit,edges,bounds,toEdit]

def zipped (hs : List (Size × Size)) (bs : List Buffer) :=
  List.zipWith (fun h b => (h.1,h.2,b)) hs bs

def typedStage (diff : Bool) (hs : List (Size × Size)) (bs : List Buffer)
    (current next : Buffer) : Result (Option (List DiskEdit)) :=
  if hs.length ≠ bs.length ∨ bs = [] then ok none
  else if diff then
    match bs with
    | [] => ok none
    | base::_ =>
      if base.val = [] then ok (some [typedLiteral next])
      else do
        let delta ← encodedDelta base next
        ok (delta.map fun e => [typedLiteral base,e])
  else if bs.length ≤ 32 then do
    let delta ← encodedDelta current next
    ok (delta.map fun e => zipped hs bs ++ [e])
  else ok (some [typedLiteral next])

def headerValues (hs : List (Size × Size)) := hs.map fun x => (x.1.val,x.2.val)
def bodyValues (bs : List Buffer) := bs.map fun x => raw x.val

theorem zipValues (hs : List (Size × Size)) (bs : List Buffer) :
    (zipped hs bs).map toEdit = List.zipWith ReplicationUnits.join (headerValues hs) (bodyValues bs) := by
  induction hs generalizing bs with
  | nil => simp [zipped,headerValues]
  | cons h hs ih =>
    cases bs with
    | nil => simp [zipped,bodyValues]
    | cons b bs =>
      simp only [zipped,headerValues,bodyValues,List.zipWith_cons_cons,List.map_cons]
      exact congrArg (List.cons (toEdit (h.1,h.2,b))) (ih bs)

theorem typedRestage (diff : Bool) (hs : List (Size × Size)) (bs : List Buffer)
    (current next : Buffer) (length : hs.length = bs.length) (nonempty : bs ≠ [])
    (limit : ∀ x, (bodyValues bs).head? = some x → x.length ≤ vecLimit) :
    ∃ xs, typedStage diff hs bs current next = ok (some xs) ∧
      restage diff (headerValues hs) (bodyValues bs) current next = ok (some (xs.map toEdit)) := by
  have guardOk : ¬ (hs.length ≠ bs.length ∨ bs = []) := by simp [length,nonempty]
  cases diff with
  | false =>
    have size : (bodyValues bs).length = bs.length := by simp [bodyValues]
    by_cases room : bs.length ≤ 32
    · obtain ⟨e,exec,delta⟩ := encodedSpec current next
      refine ⟨zipped hs bs ++ [e],?_,?_⟩
      · simp [typedStage,guardOk,room,exec]
      · simp [restage,size,room,delta,zipValues]
    · exact ⟨[typedLiteral next],by simp [typedStage,guardOk,room],by
        simp only [restage,Bool.false_eq_true,↓reduceIte,size,room]; rfl⟩
  | true =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      by_cases empty : b.val = []
      · refine ⟨[typedLiteral next],by simp [typedStage,length,empty],?_⟩
        simp [restage,bodyValues,raw,empty,typedLiteral,toEdit,literal]
      · obtain ⟨e,exec,delta⟩ := encodedSpec b next
        refine ⟨[typedLiteral b,e],by simp [typedStage,length,empty,exec],?_⟩
        have ne : raw b.val ≠ [] := by simp [raw,empty]
        have fit := limit (raw b.val) rfl
        simp [restage,bodyValues,ne,fit,asBlockEq,delta,typedLiteral,toEdit,literal]

theorem writerSource {diff head s os} (writer : Writer diff head s os)
    (hs : List (Size × Size)) (bs : List Buffer) (next : Buffer)
    (headers : headerValues hs = (entries s).map header)
    (blocks : bodyValues bs = (entries s).map Edit.body) :
    ∃ t xs, advance diff s next = ok (some t) ∧
      typedStage diff hs bs s.current next = ok (some xs) ∧ xs.map toEdit = entries t := by
  have length : hs.length = bs.length := by
    have h := congrArg List.length headers
    have b := congrArg List.length blocks
    simp [headerValues,bodyValues] at h b
    omega
  have nonempty : bs ≠ [] := by
    intro eq
    simp [eq,bodyValues,entries] at blocks
  have limit : ∀ x, (bodyValues bs).head? = some x → x.length ≤ vecLimit := by
    intro x eq
    rw [blocks,entries,List.map_cons,List.head?_cons,Option.some.injEq] at eq
    subst x
    exact baseBound writer
  obtain ⟨xs,run,proj⟩ := typedRestage diff hs bs s.current next length nonempty limit
  obtain ⟨t,adv,model⟩ := restageSpec writer next
  rw [headers,blocks,model,Result.ok.injEq,Option.some.injEq] at proj
  exact ⟨t,xs,adv,run,proj.symm⟩

theorem nextEmission {diff head s os} (writer : Writer diff head s os)
    (hs : List (Size × Size)) (bs : List Buffer) (next : Buffer)
    (headers : headerValues hs = (entries s).map header)
    (blocks : bodyValues bs = (entries s).map Edit.body)
    (fresh : Word) (inc : head.val < fresh.val) (limit : next.val.length ≤ vecLimit)
    (d : Storage) :
    ∃ t xs, advance diff s next = ok (some t) ∧
      typedStage diff hs bs s.current next = ok (some xs) ∧
      let targets := origins fresh (entries s) os (entries t)
      Writer diff fresh t targets ∧
      (∀ rs, replica.emit_edits source (editSink (recordEdit d targets)) xs [] = ok (.Ok (),rs) ↔
        writeEdits d 0 targets (entries t) = some rs) ∧
      (writeEdits d 0 targets (entries t) = none ↔
        ∃ pre x post seen, xs = pre ++ x::post ∧
          replica.emit_edits source (editSink (recordEdit d targets)) pre [] = ok (.Ok (),seen) ∧
          recordEdit d targets seen x = (.Err (),seen) ∧
          replica.emit_edits source (editSink (recordEdit d targets)) xs [] = ok (.Err (),seen)) := by
  obtain ⟨t,xs,adv,run,items⟩ := writerSource writer hs bs next headers blocks
  have freshWriter := Writer.step writer fresh inc next limit adv
  exact ⟨t,xs,adv,run,freshWriter,emittedEdits freshWriter d xs items,failedEdits freshWriter d xs items⟩

theorem literalEmission (diff : Bool) (head : Word) (positive : 0 < head.val)
    (b : Buffer) (limit : b.val.length ≤ vecLimit) (d : Storage) (rs : List Part) :
    replica.emit_edits source (editSink (recordEdit d [head])) [typedLiteral b] [] = ok (.Ok (),rs) ↔
      writeEdits d 0 [head] (entries (single b)) = some rs :=
  emittedEdits (Writer.start (diff := diff) head positive b limit) d [typedLiteral b] rfl rs

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
