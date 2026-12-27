import ReplicaDigitCursor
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

def stringEntry (s : String) (dir : Bool) : RawEntry :=
  (some s.toByteArray.data.toList,dir)

inductive RenderedEntry : RawEntry → ItemName → Prop where
  | lock (d : Bool) : RenderedEntry (stringEntry "replicas.lock" d) .lock
  | stage (tail : String) (d : Bool) :
      RenderedEntry (stringEntry (".replica-" ++ tail) d) .staging
  | published (g : Gen) (s : String) (nz : g.1.val ≠ 0) (out : cursorString g = ok s) :
      RenderedEntry (stringEntry s true) (.generation g)

theorem renderedClassify {e item} (r : RenderedEntry e item) :
    classifyRaw e = some item := by
  cases r with
  | lock d => exact (rawKinds _ d).1.mpr rfl
  | stage tail d =>
    apply (rawKinds _ d).2.mpr
    have start : ".replica-".toByteArray.data.toList = privatePrefix := rfl
    simp [String.toByteArray_append,ByteArray.data_append,start,privatePrefix]
  | published g s nz out =>
    obtain ⟨t,eq,h,_⟩ := stringRoundTrip g nz
    rw [cursorStringEq,eq,Result.ok.injEq] at out
    subst s
    exact (rawGeneration _ _).mpr ⟨by simp [stringEntry,h],nz⟩

theorem renderedScan {es : List RawEntry} {items : List ItemName}
    (image : List.Forall₂ RenderedEntry es items) :
    es.mapM classifyRaw = some items := by
  induction image with
  | nil => rfl
  | cons r _ ih => simp [List.mapM_cons,renderedClassify r,ih]
theorem renderedCTL {c q w last} (h : History c q (w,pinned,running) last)
    {live fd initial stageFS destination after syncStage renamed syncParent good}
    (steps : AtStage live fd initial stageFS)
    {n} {xs : List Gen} (prior : Live n xs) (x : Gen) (fresh : x.1.val = n+1)
    (items : List (Name (Bool × UnitKind)))
    (five : Bool) (policy : ∀ y ∈ xs, y.2.1 = five) (next : x.2.1 = five)
    (run : replica.publish (barriers
      (publishGates fd stageFS destination after syncStage renamed syncParent) good) () five =
      ok (.Uncertain,()))
    (attrs : Side → Payload) (decode : Data → Option Replication.Bundle)
    (inner : Payload → Option Manifest)
    {before : Folders} (listed : ListsTree (folderParts before) xs) (rows : Nat → ReplicaSize.Row)
    {actual : Folders}
    {es : List RawEntry} (image : List.Forall₂ RenderedEntry es items)
    (unique : (es.map Prod.fst).Nodup)
    (complete : ∀ y : Gen, ((some (ReplicaName.name y),true) ∈ es ∧ y.1.val ≠ 0) ↔ actual y ≠ none)
    (outside : ∀ y, y ≠ x → actual y = before y)
    (atomic : actual x = none ∨ actual x = some ⟨stageFS.dirs fd,rows⟩)
    (evidence :
      let kept := detected x (publicEntries items)
      let staged : Folder := ⟨stageFS.dirs fd,rows⟩
      let tree := actual
      let expected := bundle w n attrs (chosen switching kept)
      if Replication.visible switching kept then FolderEvidence tree x staged inner decode expected
      else ∀ old ∈ xs, old.1.val = n → ∀ dir, before old = some dir →
        FolderEvidence tree old dir inner decode expected) :
    let kept := detected x (publicEntries items)
    let side := chosen switching kept
    let v := MigrationCTL.version w side
    ∃ target, replica.try_newest decimalProducer ⟨es,none,∅⟩ = ok (.Ok (some target)) ∧
      Runs decimalProducer ⟨es,none,∅⟩ none (pullsNeeded (classifiedEvents none [] es)) (.Ok (some target)) ∧
      (∃ diff storage, ∃ (m : Manifest) (g : Replication.Group Manifest m) (vote : Concrete g)
        (data : Data), readFull vote target.1 diff storage = ok (some data) ∧
        decoded decode target.1.val v.number (some data) = some (attrs side,v)) ∧
      v.value.Valid ∧ Above v last ∧ AG engine (w,switching,recovered side) (guarantee engine last) := by
  have scan := renderedScan image
  exact decimalCTL h steps prior x fresh items five policy next run attrs decode inner
    listed rows scan unique complete outside atomic evidence


theorem renderedPerm {es fs : List RawEntry} {items : List ItemName}
    (p : es.Perm fs) (image : List.Forall₂ RenderedEntry es items) :
    ∃ ys, items.Perm ys ∧ List.Forall₂ RenderedEntry fs ys ∧ fs.mapM classifyRaw = some ys := by
  suffices ∃ ys, items.Perm ys ∧ List.Forall₂ RenderedEntry fs ys by
    obtain ⟨ys,perm,rel⟩ := this
    exact ⟨ys,perm,rel,renderedScan rel⟩
  induction p generalizing items with
  | nil => exact ⟨items,.refl _,image⟩
  | cons x _ ih =>
    cases image with
    | cons h t =>
      obtain ⟨ys,perm,rel⟩ := ih t
      exact ⟨_,.cons _ perm,.cons h rel⟩
  | swap x y l =>
    cases image with
    | cons h t =>
      cases t with
      | cons k u => exact ⟨_,.swap _ _ _,.cons k (.cons h u)⟩
  | trans _ _ ih jh =>
    obtain ⟨_,a,b⟩ := ih image
    obtain ⟨_,c,d⟩ := jh b
    exact ⟨_,a.trans c,d⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
