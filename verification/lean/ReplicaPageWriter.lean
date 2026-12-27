import ReplicaFrames

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage ReplicaName ReplicaNamespace
open scoped Classical
noncomputable section
open ByteWrite (Events)
open ReplicaAdapter ReplicaPipeline
open Adaptive.TypedGraph
open ReplicationUnits (Data Edit Votes)
open ReplicationUnits (literal header)
open ReplicationUnits (pages)

theorem chunkCount (xs : Data) : (pages xs).length = (xs.length + 4095)/4096 := by
  induction xs using pages.induct with
  | case1 => simp [pages]
  | case2 x xs ih =>
    rw [pages,List.length_cons,ih,List.length_drop]
    simp only [List.length_cons]
    omega

theorem chunkLength (xs : Data) (i : Nat) (hi : i < (pages xs).length) :
    (pages xs)[i].length = pageSize xs.length i := by
  induction xs using pages.induct generalizing i with
  | case1 => simp [pages] at hi
  | case2 x xs ih =>
    simp only [pages.eq_2] at hi ⊢
    cases i with
    | zero => simp [pageSize]; omega
    | succ j =>
      rw [List.getElem_cons_succ,ih,List.length_drop]
      unfold pageSize
      omega

theorem fileIndex {five crc start rs es} (files : Files five crc start rs es) :
    rs.length = es.length ∧ ∀ i (hi : i < rs.length) (he : i < es.length),
      rs[i].index.val = start + i ∧ rs[i].len.val = es[i].body.length := by
  induction files with
  | nil => simp
  | cons o i b l r slots limit config trace budget tail ih =>
    refine ⟨by simp [ih.1],?_⟩
    intro j hj he
    cases j with
    | zero => simp [record,raw]
    | succ j =>
      obtain ⟨a,z⟩ := ih.2 j (by simpa using hj) (by simpa using he)
      rw [List.getElem_cons_succ,List.getElem_cons_succ]
      exact ⟨by omega,z⟩

theorem pageGates {five crc rs} (b : Buffer)
    (files : Files five crc 0 rs (pageEntries (raw b.val))) :
    (∃ n : Size, n.val = rs.length ∧ replica.valid_page_count b.len n = ok true) ∧
    ∀ i (hi : i < rs.length),
      replica.valid_page_len b.len rs[i].index rs[i].len = ok true := by
  obtain ⟨size,idx⟩ := fileIndex files
  have count : rs.length = (b.val.length+4095)/4096 := by
    simpa [pageEntries,ReplicationUnits.plan,chunkCount,raw] using size
  have sz : b.len.val = b.val.length := rfl
  constructor
  · have le : rs.length ≤ b.len.val := by omega
    let n : Size := UScalar.ofNatCore rs.length (by scalar_tac)
    have eq : n.val = rs.length := rfl
    exact ⟨n,eq,by rw [pageCount,eq,sz,count]; simp⟩
  intro i hi
  obtain ⟨index,len⟩ := idx i hi (by omega)
  have bound : i < (pages (raw b.val)).length := by rw [chunkCount,raw,List.length_map]; omega
  have length := chunkLength (raw b.val) i bound
  simp only [pageEntries,ReplicationUnits.plan,List.getElem_map,literal] at len
  rw [pageLen,Result.ok.injEq,decide_eq_true_eq,index,Nat.zero_add,sz,len,length,raw,List.length_map]
  exact ⟨by omega,rfl⟩

theorem pageRead {head five crc} {rs : List Part} (b : Buffer)
    (written : PageWriter head (raw b.val) (rs.map Part.origin))
    (files : Files five crc 0 rs (pageEntries (raw b.val))) :
    (∃ n : Size, n.val = rs.length ∧ replica.valid_page_count b.len n = ok true) ∧
    (∀ i (hi : i < rs.length),
      replica.valid_page_len b.len rs[i].index rs[i].len = ok true) ∧
    (∀ e ∈ pageEntries (raw b.val), ∃ l r : Size, l.val = e.left ∧ r.val = e.right ∧
      replica.valid_base l r = ok true) ∧
    ∃ blocks, readParts head five crc rs = ok (some blocks) ∧
      blocks.flatten = raw b.val ∧
      ∀ image : Buffer, raw image.val = blocks.flatten →
        finalCheck crc image b.len (crc (raw b.val)) = ok true := by
  obtain ⟨count,lens⟩ := pageGates b files
  refine ⟨count,lens,?_,?_⟩
  · intro e he
    obtain ⟨block,_,rfl⟩ := List.mem_map.mp he
    exact ⟨0#usize,0#usize,rfl,rfl,(baseSpec _ _).mpr ⟨rfl,rfl⟩⟩
  obtain ⟨_,_,_,run,_⟩ := partGroups (emittedParts (pageEmissions written files))
  have eq : (pageEntries (raw b.val)).map Edit.body = pages (raw b.val) := by
    simp [pageEntries,ReplicationUnits.plan,List.map_map,Function.comp_def,literal]
  rw [eq] at run
  refine ⟨_,run,ReplicationUnits.pageJoin _,?_⟩
  intro image same
  rw [ReplicationUnits.pageJoin] at same
  apply (finalCheckSpec _ _ _ _).mpr
  exact ⟨by simpa [raw] using congrArg List.length same,by rw [same]⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
