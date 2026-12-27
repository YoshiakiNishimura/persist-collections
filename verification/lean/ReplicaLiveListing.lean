import ReplicaListingCut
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
open MigrationCTL.Phase

theorem liveNonzero {n} {xs : List Gen} (prior : Live n xs) :
    ∀ g ∈ xs, g.1.val ≠ 0 := by
  induction prior with
  | initial x one => simp [one]
  | publish _ x fresh ih => rw [List.forall_mem_cons]; exact ⟨by omega,ih⟩
  | retire _ i _ ih => exact fun g h => ih g (List.mem_filter.mp h).1
  | enumerate _ p ih => exact fun g h => ih g (p.mem_iff.mpr h)

def namedDir (g : Gen) : RawEntry := (some (ReplicaName.name g),true)

theorem liveBaseline {n} {xs : List Gen} (prior : Live n xs) :
    List.Forall₂ RenderedEntry (xs.map namedDir) (xs.map Name.generation) ∧
    publicEntries (xs.map Name.generation) = xs ∧
    ((xs.map namedDir).map Prod.fst).Nodup := by
  have nz := liveNonzero prior
  have nd := (ReplicaNamespace.invariant prior).1
  clear prior
  induction xs with
  | nil => exact ⟨.nil,rfl,by simp⟩
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rw [List.forall_mem_cons] at nz
    obtain ⟨rel,cov,uniq⟩ := ih nz.2 nd.2
    obtain ⟨s,e,shape,_⟩ := stringRoundTrip x nz.1
    have head : RenderedEntry (namedDir x) (.generation x) := by
      unfold namedDir
      rw [← shape]
      exact .published x s nz.1 ((cursorStringEq x).trans e)
    refine ⟨.cons head rel,by simp [publicEntries,cov],?_⟩
    rw [List.map_cons,List.map_cons,List.nodup_cons]
    refine ⟨?_,uniq⟩
    intro mem
    rw [List.map_map] at mem
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp mem
    have names : ReplicaName.name y = ReplicaName.name x := Option.some.inj eq
    have py := parseCanonical y (nz.2 y hy)
    rw [names,parseCanonical x nz.1,Option.some.injEq] at py
    exact nd.1 (List.mem_map.mpr ⟨y,hy,by rw [py]⟩)

def stagedDir (s : String) := stringEntry (".replica-" ++ s) true

theorem stageBytes (s : String) : (stagedDir s).1 =
    some (privatePrefix ++ s.toByteArray.data.toList) := by
  simp only [stagedDir,stringEntry,String.toByteArray_append,ByteArray.data_append,Array.toList_append]
  rfl

def baseline (xs : List Gen) (tails : List String) :=
  stringEntry "replicas.lock" false :: (tails.map stagedDir ++ xs.map namedDir)

theorem baselineFacts {n} {xs : List Gen} (prior : Live n xs)
    (tails : List String) (distinct : tails.Nodup) :
    ∃ items, List.Forall₂ RenderedEntry (baseline xs tails) items ∧
      publicEntries items = xs ∧ ((baseline xs tails).map Prod.fst).Nodup := by
  obtain ⟨rel,cov,uniq⟩ := liveBaseline prior
  have build : ∃ items, List.Forall₂ RenderedEntry (tails.map stagedDir ++ xs.map namedDir) items ∧
      publicEntries items = xs ∧ ((tails.map stagedDir ++ xs.map namedDir).map Prod.fst).Nodup := by
    induction tails with
    | nil => exact ⟨_,rel,cov,uniq⟩
    | cons s ss ih =>
      rw [List.nodup_cons] at distinct
      obtain ⟨items,r,c,u⟩ := ih distinct.2
      refine ⟨.staging :: items,.cons (.stage s true) r,c,?_⟩
      rw [List.map_cons,List.cons_append,List.map_cons,List.nodup_cons]
      refine ⟨?_,u⟩
      rw [List.map_append,List.mem_append,List.map_map,List.map_map]
      rintro (h|h)
      · obtain ⟨t,ht,e⟩ := List.mem_map.mp h
        simp only [Function.comp_apply,stageBytes,Option.some.injEq,List.append_cancel_left_eq] at e
        have eq : t = s := String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp e))
        exact distinct.1 (eq ▸ ht)
      · obtain ⟨g,_,e⟩ := List.mem_map.mp h
        simp [namedDir,stageBytes,ReplicaName.name,fixed,privatePrefix] at e
  obtain ⟨items,r,c,u⟩ := build
  refine ⟨.lock :: items,.cons (.lock false) r,c,?_⟩
  rw [baseline,List.map_cons,List.nodup_cons]
  refine ⟨?_,u⟩
  change some lockBytes ∉ _
  rw [List.map_append,List.mem_append,List.map_map,List.map_map]
  rintro (h|h)
  · obtain ⟨t,_,e⟩ := List.mem_map.mp h
    simp [stageBytes,privatePrefix,lockBytes] at e
  · obtain ⟨g,_,e⟩ := List.mem_map.mp h
    simp [namedDir,ReplicaName.name,fixed,lockBytes] at e
theorem liveListingCTL {c q w last} (h : History c q (w,pinned,running) last)
    {live fd initial stageFS destination after syncStage renamed syncParent good}
    (steps : AtStage live fd initial stageFS)
    {n} {xs : List Gen} (prior : Live n xs) (x : Gen) (fresh : x.1.val = n+1)
    (five : Bool) (policy : ∀ y ∈ xs, y.2.1 = five) (next : x.2.1 = five)
    (run : replica.publish (barriers
      (publishGates fd stageFS destination after syncStage renamed syncParent) good) () five =
      ok (.Uncertain,()))
    (attrs : Side → Payload) (decode : Data → Option Replication.Bundle)
    (inner : Payload → Option Manifest)
    {before : Folders} (listed : ListsTree (folderParts before) xs) (rows : Nat → ReplicaSize.Row)
    {actual : Folders}
    {es : List RawEntry} (tails : List String) (distinct : tails.Nodup)
    (order : es.Perm (listingCut (baseline xs tails) actual x))
    (outside : ∀ y, y ≠ x → actual y = before y)
    (atomic : actual x = none ∨ actual x = some ⟨stageFS.dirs fd,rows⟩)
    (evidence :
      let kept := decide (actual x ≠ none)
      let staged : Folder := ⟨stageFS.dirs fd,rows⟩
      let tree := actual
      let expected := bundle w n attrs (chosen switching kept)
      if Replication.visible switching kept then FolderEvidence tree x staged inner decode expected
      else ∀ old ∈ xs, old.1.val = n → ∀ dir, before old = some dir →
        FolderEvidence tree old dir inner decode expected) :
    let kept := decide (actual x ≠ none)
    let side := chosen switching kept
    let v := MigrationCTL.version w side
    ∃ target, replica.try_newest decimalProducer ⟨es,none,∅⟩ = ok (.Ok (some target)) ∧
      Runs decimalProducer ⟨es,none,∅⟩ none (pullsNeeded (classifiedEvents none [] es)) (.Ok (some target)) ∧
      (∃ diff storage, ∃ (m : Manifest) (g : Replication.Group Manifest m) (vote : Concrete g)
        (data : Data), readFull vote target.1 diff storage = ok (some data) ∧
        decoded decode target.1.val v.number (some data) = some (attrs side,v)) ∧
      v.value.Valid ∧ Above v last ∧ AG engine (w,switching,recovered side) (guarantee engine last) := by
  obtain ⟨_,base,covers,unique⟩ := baselineFacts prior tails distinct
  exact listingCTL h steps prior x fresh five policy next run attrs decode inner listed
    rows base covers unique order outside atomic evidence

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
