import ReplicaChainSlots

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage ReplicaName ReplicaNamespace
open scoped Classical
noncomputable section
open ByteWrite (Events)
open ReplicaAdapter ReplicaPipeline
open Adaptive.TypedGraph
open ReplicationUnits (Data Edit Votes)
open ReplicationUnits (literal header)

def restage (diff : Bool) (headers : List (Nat × Nat)) (blocks : List Data)
    (current next : Buffer) : Result (Option (List Edit)) :=
  if diff then
    match blocks with
    | [] => ok none
    | base::_ =>
      if base = [] then ok (some [literal (raw next.val)])
      else if h : base.length ≤ vecLimit then do
        let delta ← rustEdit (asBlock base h) next
        ok (delta.map fun e => [literal base,e])
      else ok none
  else if blocks.length ≤ 32 then do
    let delta ← rustEdit current next
    ok (delta.map fun e => List.zipWith ReplicationUnits.join headers blocks ++ [e])
  else ok (some [literal (raw next.val)])

theorem baseBound {diff head s os} (writer : Writer diff head s os) :
    (raw s.base.val).length ≤ vecLimit := by
  have h := (writerInvariant writer).2.2.2.1
  simpa [ReplicationUnits.splice,literal] using h

theorem asBlockEq (b : Buffer) (fit : (raw b.val).length ≤ vecLimit) :
    asBlock (raw b.val) fit = b := by
  ext
  simp [asBlock,unpackRaw]

theorem restageSpec {diff head s os} (writer : Writer diff head s os) (next : Buffer) :
    ∃ t, advance diff s next = ok (some t) ∧
      restage diff ((entries s).map header) ((entries s).map Edit.body) s.current next =
        ok (some (entries t)) := by
  obtain ⟨ok,legal⟩ := timelineOk (writerInvariant writer).1
  obtain ⟨t,exec,_⟩ := advanceOk diff s next ok legal
  refine ⟨t,exec,?_⟩
  cases diff with
  | false =>
    by_cases room : (entries s).length ≤ 32
    · obtain ⟨e,run,_⟩ := editSplice s.current next
      have keep : retainedEdits s = entries s := ReplicationUnits.combine _
      simp only [advance,Bool.false_eq_true,↓reduceIte,room,run,bind_ok,Option.map_some,
        keep,Result.ok.injEq,Option.some.injEq] at exec
      subst t
      simp only [restage,Bool.false_eq_true,↓reduceIte,List.length_map,room,run,bind_ok,
        Option.map_some,ReplicationUnits.combine]
      rfl
    · have eq : t = single next := by simpa [advance,room,eq_comm] using exec
      simp only [restage,Bool.false_eq_true,↓reduceIte,List.length_map,room,eq]
      rfl
  | true =>
    have fit := baseBound writer
    by_cases empty : s.base.val = []
    · have eq : t = single next := by simpa [advance,empty,eq_comm] using exec
      simp [restage,entries,literal,empty,raw,eq,single]
    obtain ⟨e,run,_⟩ := editSplice s.base next
    simp [advance,empty,run] at exec
    subst t
    have ne : raw s.base.val ≠ [] := by simp [raw,empty]
    simp only [restage,entries,List.map_cons,literal,ne,↓reduceIte,fit,asBlockEq,run,bind_ok,
      Option.map_some]
    simp

theorem decodedRestage {diff head s os rs} {d : Storage} (writer : Writer diff head s os)
    (run : writeEdits d 0 os (entries s) = some rs)
    (live : SurvivingEdits d 0 os (entries s))
    {g : Replication.Group Summary (summary d.crc s)} (manifest : Concrete g)
    (fresh : Word) (inc : head.val < fresh.val) (next : Buffer)
    (limit : next.val.length ≤ vecLimit) :
    ∃ metaData blocks current t,
      ReplicaVote.read manifest = ok (some metaData) ∧
      readParts head d.five d.crc rs = ok (some blocks) ∧
      readChain manifest head d.five diff d.crc rs = ok (some (raw current.val)) ∧
      current = s.current ∧ blocks.head? = some (raw s.base.val) ∧
      metaData.headers.length = blocks.length ∧
      List.zipWith ReplicationUnits.join metaData.headers blocks = entries s ∧
      restage diff metaData.headers blocks current next = ok (some (entries t)) ∧
      Writer diff fresh t (origins fresh (entries s) os (entries t)) := by
  obtain ⟨hist,_,emitted⟩ := chainSlots writer run live
  have parts := emittedParts emitted
  obtain ⟨_,_,_,read,_⟩ := partGroups parts
  obtain ⟨t,advanceRun,step⟩ := restageSpec writer next
  exact ⟨_,_,s.current,t,ReplicaVote.readSpec manifest,read,readTimeline hist parts manifest,rfl,rfl,
    by simp [summary],ReplicationUnits.combine _,step,.step writer fresh inc next limit advanceRun⟩

theorem firstHistory (diff : Bool) (head : Word) (positive : 0 < head.val)
    (b : Buffer) (limit : b.val.length ≤ vecLimit) :
    Writer diff head (single b) [head] ∧ entries (single b) = [literal (raw b.val)] :=
  ⟨.start head positive b limit,rfl⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
