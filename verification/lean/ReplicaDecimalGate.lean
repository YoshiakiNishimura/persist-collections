import ReplicaSeenTree
import ReplicaDecimal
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

theorem legalDecimal (k n : Nat) :
    ∀ b ∈ (digits k n).map unpack, legal b := by
  induction k generalizing n with
  | zero => simp [digits]
  | succ k ih =>
    rw [digits,List.map_cons,List.forall_mem_cons]
    refine ⟨?_,ih _⟩
    simp [legal,unpack]
    omega

theorem decimalFrame (w : Word) (nz : w.val ≠ 0) :
    replica.generation_number source ((digits 20 w.val).reverse.map unpack) 20#usize =
      ok (some w) := by
  rw [numberIff]
  refine ⟨rfl,?_,nz,?_⟩
  · rw [List.map_reverse]
    simpa using legalDecimal 20 w.val
  · have bound : w.val < 2^64 := w.hBounds
    simpa only [evalDigits,List.foldl_map,unpack,decimal,UScalar.ofNatCore_val_eq] using
      decimalDigits 20 w.val (by omega)

def layoutBytes (tail : Payload) : Option (Bool × UnitKind) := do
  let five ← if tail.take 2 = [45,51] then some false
    else if tail.take 2 = [45,53] then some true else none
  let unit ← if tail.drop 2 = [] then some UnitKind.whole
    else if tail.drop 2 = suffix .page then some .page
    else if tail.drop 2 = suffix .log then some .log
    else if tail.drop 2 = suffix .diff then some .diff else none
  return (five,unit)

def gate (bs : Payload) (w : Option Word) := do
  let n ← w
  let kind ← layoutBytes (bs.drop 24)
  let g : Gen := (n,kind)
  if name g = bs then some g else none

def readName (bs : Payload) : Result (Option Gen) := do
  if bs.length < 24 then ok none else
    let w ← replica.generation_number source (((bs.drop 4).take 20).map unpack) 20#usize
    ok (gate bs w)

theorem readCanonical (g : Gen) (nz : g.1.val ≠ 0) :
    readName (name g) = ok (some g) := by
  have shape : (name g).drop 4 =
      (digits 20 g.1.val).reverse ++ ([45,if g.2.1 then 53 else 51] ++ suffix g.2.2) := by
    simp [name,fixed]
  have len : (digits 20 g.1.val).reverse.length = 20 := by simp [digitsLen]
  have tail : (name g).drop 24 = [45,if g.2.1 then 53 else 51] ++ suffix g.2.2 := by
    rw [show 24 = 4 + 20 by rfl,← List.drop_drop,shape]
    exact (show ∀ a b : Payload, a.length = 20 → (a ++ b).drop 20 = b by intro a b e; rw [← e]; simp) _ _ len
  have count : ¬(name g).length < 24 := by rw [name,List.length_append,fixedLen]; omega
  have take : ((name g).drop 4).take 20 = (digits 20 g.1.val).reverse := by
    rw [shape]
    exact (show ∀ a b : Payload, a.length = 20 → (a ++ b).take 20 = a by intro a b e; rw [← e]; simp) _ _ len
  rw [readName,ite_eq_right count,take,decimalFrame _ nz,bind_ok]
  have layout : layoutBytes ((name g).drop 24) = some g.2 := by
    rw [tail]
    rcases g with ⟨w,b,u⟩
    cases b <;> cases u <;> simp [layoutBytes,suffix]
  simp [gate,layout]

theorem readSound {bs : Payload} {g : Gen} (h : readName bs = ok (some g)) :
    g.1.val ≠ 0 ∧ name g = bs := by
  unfold readName at h
  split at h
  · simp at h
  · have total : ∃ w, replica.generation_number source (((bs.drop 4).take 20).map unpack)
        20#usize = ok w := by rw [number]; exact ⟨_,rfl⟩
    obtain ⟨w,hx⟩ := total
    rw [hx,bind_ok] at h
    cases w with
    | none => simp [gate] at h
    | some n =>
      have nz := ((numberIff _ _ _).mp hx).2.2.1
      cases layout : layoutBytes (bs.drop 24) with
      | none => simp [gate,layout] at h
      | some kind =>
        simp [gate,layout] at h
        rcases h with ⟨eq,rfl⟩
        exact ⟨nz,eq⟩

theorem readEq (bs : Payload) : readName bs = ok (parseName bs) := by
  cases eq : parseName bs with
  | some g =>
    obtain ⟨nz,rfl⟩ := parseSound eq
    exact readCanonical g nz
  | none =>
    have total : ∃ result, readName bs = ok result := by
      unfold readName
      split
      · exact ⟨_,rfl⟩
      · rw [number,bind_ok]; exact ⟨_,rfl⟩
    obtain ⟨_|g,h⟩ := total
    · exact h
    · rw [parseIff.mpr (readSound h)] at eq
      contradiction

def decimalProduce (e : RawEntry) (s : DirectoryCursor) : Result (Option RustEntry × DirectoryCursor) :=
  match e.1 with
  | none => ok (some (.Err 0),s)
  | some bs => do
    let lock := decide (bs = lockBytes)
    let temp := decide (bs.take 9 = privatePrefix)
    let dir := !lock && !temp && e.2
    let info ← if dir then readName bs else ok none
    let ((policy,event),seen) ← replica.directory_step seenSet s.seen s.policy lock temp dir info
    let result : RustEntry := match event with
      | none => .Err 0
      | some value => .Ok value
    ok (some result,{s with policy,seen})


theorem decimalStep (e : RawEntry) (s : DirectoryCursor) :
    decimalProduce e s = kernelProduce e s := by
  rcases e with ⟨_|bs,dir⟩
  · rfl
  simp only [decimalProduce,kernelProduce,readEq]
  split_ifs <;> simp only [bind_ok,uncurry] <;> congr 1

def decimalProducer : folding.Source DirectoryCursor RustEntry where
  next_item s := match s.entries with
    | [] => ok (none,s)
    | e::es => decimalProduce e {s with entries := es}

theorem decimalProducerEq : decimalProducer = kernelProducer := by
  unfold decimalProducer kernelProducer
  congr 1
  funext s
  cases h : s.entries <;> simp [decimalStep]

theorem decimalCTL {c q w last} (h : History c q (w,pinned,running) last)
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
    {es : List RawEntry} (scan : es.mapM classifyRaw = some items)
    (unique : (es.map Prod.fst).Nodup)
    (complete : ∀ y : Gen, ((some (name y),true) ∈ es ∧ y.1.val ≠ 0) ↔ actual y ≠ none)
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
  rw [decimalProducerEq]
  exact kernelDirectoryCTL h steps prior x fresh items five policy next run attrs decode inner
    listed rows scan unique complete outside atomic evidence

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
