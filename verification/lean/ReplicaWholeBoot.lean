import ReplicaRejectedRescan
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

def rowSlice {α : Type} (xs : List α) : Option (Slice α) :=
  if h : xs.length ≤ Usize.max then some (Slice.from xs h) else none

theorem rowSliceEq {α : Type} (xs : List α) (s : Slice α) (eq : s.val = xs) :
    rowSlice xs = some s := by
  subst xs
  have bound : s.val.length ≤ Usize.max := by scalar_tac
  rw [rowSlice,dite_eq_left bound]
  exact congrArg some (Slice.ext _ _ (Slice.from_val _ _))

def readEnvelopeRows (five : Bool) (rows : List ReplicaSize.Row) (f : PairDigest)
    (pre : Buffer) : Result (Option Payload) :=
  match rowSlice (rows.map Prod.fst) with
  | none => ok none
  | some sizes => do
    let len ← replica.majority_size sizes five
    match len with
    | none => ok none
    | some n =>
      match typedSize n.val, rowSlice (rows.map (ReplicaSize.gated n)) with
      | some expected, some slots => do
        let s := exactSlots expected slots
        let idx ← replica.majority s five
        match picked s idx with
        | none => ok none
        | some bytes => do
          let opened ← replica.open_sealed pairAdapter f bytes pre
          ok (opened.map fun b => raw b.val)
      | _, _ => ok none

theorem envelopeExecution {five rows f pre body} (vote : EnvelopeRead five rows f pre body) :
    readEnvelopeRows five rows f pre = ok (some (raw body.val)) := by
  obtain ⟨len,sizes,slots,expected,sz,sl,length,major,idx,bytes,out,pick,selected,opened,eq⟩ := vote
  have size : typedSize len.val = some expected := length ▸ sizeInverse expected
  simp [readEnvelopeRows,rowSliceEq _ _ sz,major,size,rowSliceEq _ _ sl,pick,selected,opened,eq]

def openWhole (es : List RawEntry) (rows : List ReplicaSize.Row) (f : PairDigest) :
    Result (Option (Gen × Payload)) := do
  let found ← replica.try_newest decimalProducer ⟨es,none,∅⟩
  match found with
  | .Ok (some g) =>
    match g.2.2, typedBlock (ReplicaName.name g) with
    | .whole, some pre => do
      let data ← readEnvelopeRows g.2.1 rows f pre
      ok (data.map fun bytes => (g,bytes))
    | _, _ => ok none
  | _ => ok none

theorem openWholeBoot {es five rows f pre body}
    (present : BootPresent es (firstGen five .whole))
    (named : raw pre.val = ReplicaName.name (firstGen five .whole))
    (vote : EnvelopeRead five rows f pre body) :
    openWhole es rows f = ok (some (firstGen five .whole,raw body.val)) ∧
    CacheHistory 1 [firstGen five .whole] (firstGen five .whole) false := by
  refine ⟨?_,firstCache five .whole⟩
  have header : typedBlock (ReplicaName.name (firstGen five .whole)) = some pre := by
    rw [← named,blockInverse]
  simp [openWhole,present.2,header,show (firstGen five .whole).2.2 = .whole from rfl,
    show (firstGen five .whole).2.1 = five from rfl,envelopeExecution vote]

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
