import ReplicaNameOffsets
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

def parseTail (b : Buffer) : Result (Option (Bool × UnitKind)) := do
  let opt ← core.slice.index.SliceIndexRangeToUsizeSlice.get ⟨2#usize⟩ b
  match opt with
  | none => ok none
  | some p => do
    let policy := raw p.val
    let five := if policy = [45,51] then some false
      else if policy = [45,53] then some true else none
    match five with
    | none => ok none
    | some flag => do
      let rest ← core.slice.index.SliceIndexRangeFromUsizeSlice.index ⟨2#usize⟩ b
      let xs := raw rest.val
      let unit := if xs = [] then some UnitKind.whole
        else if xs = [45,112] then some .page
        else if xs = [45,108] then some .log
        else if xs = [45,100] then some .diff else none
      ok (unit.map (flag,·))

theorem parseTailEq (b : Buffer) : parseTail b = ok (layoutBytes (raw b.val)) := by
  by_cases h : 2 ≤ b.val.length
  · simp [parseTail,layoutBytes,core.slice.index.SliceIndexRangeToUsizeSlice.get,
      core.slice.index.SliceIndexRangeFromUsizeSlice.index,h,List.slice,raw,suffix,
      List.map_take,List.map_drop]
    grind
  · have short : ∀ c : UInt8, (raw b.val).take 2 ≠ [45,c] := by
      intro c e
      have := congrArg List.length e
      simp [raw] at this
      omega
    simp [parseTail,layoutBytes,core.slice.index.SliceIndexRangeToUsizeSlice.get,h,short]

def checkLayout (b : Buffer) (w : Option Word) : Result (Option Gen) := do
  match w with
  | none => ok none
  | some n => do
    let tail ← core.slice.index.SliceIndexRangeFromUsizeSlice.index ⟨24#usize⟩ b
    let parsed ← parseTail tail
    ok (parsed.bind fun k => if name (n,k) = raw b.val then some (n,k) else none)

theorem checkLayoutEq (b : Buffer) (w : Option Word) (h : 24 ≤ b.val.length) :
    checkLayout b w = ok (gate (raw b.val) w) := by
  cases w with
  | none => rfl
  | some n =>
    simp [checkLayout,core.slice.index.SliceIndexRangeFromUsizeSlice.index,h,parseTailEq,
      gate,raw,List.map_drop]

def checkedName (b : Buffer) : Result (Option Gen) := do
  let opt ← core.slice.index.SliceIndexRangeUsizeSlice.get ⟨4#usize,24#usize⟩ b
  match opt with
  | none => ok none
  | some ds => do
    let w ← replica.generation_number source ds.val ds.len
    checkLayout b w

theorem checkedNameEq (b : Buffer) : checkedName b = ok (parseName (raw b.val)) := by
  rw [← readBufferEq]
  by_cases h : 24 ≤ b.val.length
  · simp [checkedName,readBuffer,core.slice.index.SliceIndexRangeUsizeSlice.get,h,
      checkLayoutEq b _ h]
  · simp [checkedName,readBuffer,core.slice.index.SliceIndexRangeUsizeSlice.get,h]

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
