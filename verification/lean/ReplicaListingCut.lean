import ReplicaRenderedScan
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

def listingCut (old : List RawEntry) (actual : Folders) (x : Gen) :=
  if actual x = none then old else (some (ReplicaName.name x),true) :: old

theorem listingFacts {n} {xs : List Gen} (prior : Live n xs)
    (x : Gen) (fresh : x.1.val = n+1)
    {before actual : Folders} (listed : ListsTree (folderParts before) xs)
    (outside : ∀ y, y ≠ x → actual y = before y)
    {old es : List RawEntry} {items : List ItemName}
    (base : List.Forall₂ RenderedEntry old items)
    (covers : publicEntries items = xs)
    (distinct : (old.map Prod.fst).Nodup)
    (order : es.Perm (listingCut old actual x)) :
    (es.map Prod.fst).Nodup ∧
      ∀ y : Gen, ((some (ReplicaName.name y),true) ∈ es ∧ y.1.val ≠ 0) ↔ actual y ≠ none := by
  have absent : x ∉ xs := by
    intro hx
    have := (ReplicaNamespace.invariant prior).2.1 x hx
    omega
  have mem := rawMember (renderedScan base)
  rw [covers] at mem
  have unused : some (ReplicaName.name x) ∉ old.map Prod.fst := by
    intro used
    obtain ⟨⟨bs,d⟩,hd,eq⟩ := List.mem_map.mp used
    change bs = _ at eq
    subst bs
    cases d with
    | true => exact absent ((mem x).mpr ⟨hd,by omega⟩)
    | false =>
      have success : ∀ e ∈ old, ∃ item, RenderedEntry e item := by
        clear mem covers distinct order used hd
        induction base with
        | nil => simp
        | cons h _ ih => simp only [List.mem_cons]; grind
      obtain ⟨_,r⟩ := success _ hd
      have c := renderedClassify r
      simp [classifyRaw,ReplicaName.name,fixed,lockBytes,privatePrefix] at c
  constructor
  · rw [(order.map Prod.fst).nodup_iff]
    unfold listingCut
    split <;> simp [distinct,unused]
  intro y
  rw [order.mem_iff]
  by_cases same : y = x
  · subst y
    have nz : x.1.val ≠ 0 := by omega
    unfold listingCut
    split <;> simp_all
  · by_cases zero : y.1.val = 0
    · rw [outside y same,← show y ∈ xs ↔ before y ≠ none by simpa [folderParts] using listed y,mem]
      simp [zero]
    have diff : ReplicaName.name y ≠ ReplicaName.name x := by
      intro eq
      have canon := parseCanonical x (by omega)
      rw [← eq] at canon
      exact same (Option.some.inj ((parseCanonical y zero).symm.trans canon))
    rw [outside y same,← show y ∈ xs ↔ before y ≠ none by simpa [folderParts] using listed y,mem]
    unfold listingCut
    split <;> simp [diff]

theorem listingImage {old es : List RawEntry} {items : List ItemName}
    (base : List.Forall₂ RenderedEntry old items)
    {actual : Folders} {x : Gen} (nz : x.1.val ≠ 0)
    (order : es.Perm (listingCut old actual x)) :
    ∃ ys, List.Forall₂ RenderedEntry es ys := by
  unfold listingCut at order
  split at order
  · obtain ⟨ys,_,h,_⟩ := renderedPerm order.symm base
    exact ⟨ys,h⟩
  obtain ⟨s,e,shape,_⟩ := stringRoundTrip x nz
  have head : RenderedEntry (some (ReplicaName.name x),true) (.generation x) := by
    rw [← shape]
    exact .published x s nz ((cursorStringEq x).trans e)
  obtain ⟨ys,_,h,_⟩ := renderedPerm order.symm (.cons head base)
  exact ⟨ys,h⟩

theorem listingCTL {c q w last} (h : History c q (w,pinned,running) last)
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
    {old es : List RawEntry} {baseItems : List ItemName}
    (base : List.Forall₂ RenderedEntry old baseItems) (covers : publicEntries baseItems = xs)
    (distinct : (old.map Prod.fst).Nodup) (order : es.Perm (listingCut old actual x))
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
  obtain ⟨unique,complete⟩ := listingFacts prior x fresh listed outside base covers distinct order
  obtain ⟨items,image⟩ := listingImage base (by omega : x.1.val ≠ 0) order
  have det : detected x (publicEntries items) = decide (actual x ≠ none) := by
    simp [detected,rawMember (renderedScan image),complete]
  rw [← det] at evidence ⊢
  exact renderedCTL h steps prior x fresh items five policy next run attrs decode inner listed
    rows image unique complete outside atomic evidence

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
