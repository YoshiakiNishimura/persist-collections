import ReplicaGlobalCuts
namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage
open Adaptive.TypedGraph
open ReplicationUnits (Edit Data literal header)
open Planner.Folding (source)
open scoped Classical
noncomputable section
open Adaptive.TypedGraph.AdaptiveReplication
open PersistCollections RepeatedRecoveryCTL RecoveryCTL.Mode
open MigrationCTL (Side engine)
open Replication (chosen bundle)
open ReplicaName ReplicaNamespace ReplicaAdapter ReplicaPipeline

open ReplicaDecimal
namespace HeldRoot

def entryOf (row : Part) (x : DiskEdit) : Descriptor :=
  ⟨row.origin,row.len.val,row.sum,(toEdit x).left,(toEdit x).right⟩

def emittedPlan (d : Storage) (bytes : Buffer) (rows : List Part) (xs : List DiskEdit) : Manifest :=
  ⟨bytes.len,d.crc (raw bytes.val),List.zipWith entryOf rows xs⟩

theorem prefixEntries {d head p os n xs rows}
    (pref : PrefixRows d head p os n xs rows) :
    List.zipWith entryOf rows xs =
      List.zipWith (describe d.crc) (originsAt head p os n xs) (xs.map toEdit) := by
  induction xs generalizing n rows with
  | nil => simp [originsAt]
  | cons x xs ih =>
    cases rows with
    | nil => have := pref.1; simp at this
    | cons row rows =>
      have tail : PrefixRows d head p os (n+1) xs rows := by
        refine ⟨by simpa using pref.1,?_⟩
        intro j y hit
        obtain ⟨v,atRow,atIndex⟩ := pref.2 (j+1) y (by simpa)
        refine ⟨v,by simpa using atRow,?_⟩
        rw [show n+1+j = n+(j+1) by omega]
        exact atIndex
      obtain ⟨v,atRow,one⟩ := pref.2 0 x rfl
      simp only [List.getElem?_cons_zero,Option.some.injEq] at atRow
      subst v
      simp only [originsAt,List.map_cons,List.zipWith_cons_cons,ih tail]
      simp only [Nat.add_zero,atEdit,writeRecord] at one
      split at one <;> try contradiction
      split at one <;> try contradiction
      split at one <;> try contradiction
      rw [Option.some.injEq] at one
      subst row
      simp [entryOf,record,describe,Slice.len,asBlock,raw,List.map_map,
        Function.comp_def,unpack,UScalar.ofNatCore_val_eq]

theorem emittedPlanEq {d head p os xs rows} (bytes : Buffer)
    (run : replica.emit_edits source (editSink (guardedStep d head p os)) xs [] =
      ok (.Ok (),rows)) :
    rows.length = xs.length ∧
    emittedPlan d bytes rows xs = writtenPlan d bytes (originsAt head p os 0 xs) xs := by
  obtain ⟨rs,eq,pref⟩ := extractedPrefix d head p os [] xs run
  simp only [List.nil_append] at eq
  subst rows
  exact ⟨pref.1,by unfold emittedPlan writtenPlan; rw [prefixEntries pref]; rfl⟩

theorem failedEntries {d head p os xs rows}
    (run : replica.emit_edits source (editSink (guardedStep d head p os)) xs [] =
      ok (.Err (),rows)) :
    ∃ done x rest, xs = done ++ x::rest ∧ rows.length = done.length ∧
      List.zipWith entryOf rows done =
        List.zipWith (describe d.crc) (originsAt head p os 0 done) (done.map toEdit) ∧
      atEdit d head p os done.length x = none := by
  obtain ⟨done,x,rest,rs,eq,out,pref,fail⟩ := extractedPrefix d head p os [] xs run
  simp only [List.nil_append] at out
  subst rows
  exact ⟨done,x,rest,eq,pref.1,prefixEntries pref,by simpa using fail⟩

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
