import ReplicaNamedChain
import ReplicaManifestCTL
import ReplicaNamedBudget
import ReplicaHistoryCTL
import ReplicaNamedRead
import ReplicaEmit
import ReplicaPartKeys
import ReplicaParts
import ReplicaDecimalSlots
import ReplicaManifestNames
import ReplicaBoundPin
import ReplicaStageRetry
import ReplicaIdentityChecks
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

structure Retained (m : PartMedia) (five : Bool) (i : Nat) (o : Word) (x : Payload) : Prop where
  stable : ∀ (idx : Size), idx.val = i → ∀ hx : x.length ≤ vecLimit,
    let frame := asFrame o idx x hx
    ∀ j, j < (width five).val → m.bad (i,j) = false →
      (i,j) ∈ m.keys ∧ (m.read (i,j)).1.map (fun n => n.val) = some frame.len.val ∧
      (m.read (i,j)).2.map (fun v => v.val) = some frame.val
  budget : 2 * ((List.range (width five).val).map (fun j => m.bad (i,j))).count true <
    (width five).val

def retainedList (m : PartMedia) (five : Bool) : Nat → List Word → List Edit → Prop
  | i, o::os, e::es => Retained m five i o e.body ∧ retainedList m five (i+1) os es
  | _, _, _ => True

theorem writtenPart {d : Storage} {m : PartMedia} {head i o r} {e : Edit}
    (trace : ∀ i j, m.attempt (i,j) = d.attempts i j)
    (run : writeRecord d i o e.body = some r)
    (keep : Retained m d.five i o e.body)
    (valid : replica.valid_origin o head = ok true) :
    ∃ b frame, OnDisk m head d.five d.crc i r e b frame := by
  unfold writeRecord at run
  split at run
  next hn =>
    split at run
    next hx =>
      simp only at run
      split at run
      next success =>
        let idx : Size := UScalar.ofNatCore i hn
        let b := asBlock e.body hx
        let frame := asFrame o idx e.body hx
        cases Option.some.inj run
        refine ⟨b,frame,rfl,valid,rfl,rfl,asBlockRaw _ _,?_,?_,keep.stable idx rfl hx,keep.budget⟩
        · exact ⟨_,(tagSpec o idx).choose_spec.1,by simp [frame,asFrame,buildFrame,frameBytes,b]⟩
        · intro j hj
          rw [trace]
          exact ⟨_,acceptedOutput _ _ ((slotSuccess _ _ _).mp success j (List.mem_range.mpr hj))⟩
      next => contradiction
    next => contradiction
  next => contradiction

theorem storedFromWrites {d : Storage} {m : PartMedia} {head i os es rs}
    (trace : ∀ i j, m.attempt (i,j) = d.attempts i j)
    (run : writeEdits d i os es = some rs)
    (keep : retainedList m d.five i os es)
    (valid : InRange head os) :
    ∃ attached, StoredList m head d.five d.crc i rs attached es := by
  induction es generalizing i os rs with
  | nil =>
    cases os <;> simp [writeEdits] at run
    subst rs
    exact ⟨[],.nil⟩
  | cons e es ih =>
    cases os with
    | nil => simp [writeEdits] at run
    | cons o os =>
      simp only [writeEdits,Option.bind_eq_bind,Option.bind_eq_some_iff,
        pure,Option.some.injEq] at run
      obtain ⟨r,first,tail,rest,rfl⟩ := run
      rw [retainedList] at keep
      obtain ⟨b,frame,one⟩ := writtenPart trace first keep.1
        ((originSpec o head).mpr (valid o (by simp)))
      obtain ⟨attached,others⟩ := ih rest keep.2 (fun x hx => valid x (by simp [hx]))
      exact ⟨_,.cons one others⟩

theorem storedWriter {diff head s os rs} {d : Storage} {m : PartMedia}
    (writer : Writer diff head s os)
    (trace : ∀ i j, m.attempt (i,j) = d.attempts i j)
    (run : writeEdits d 0 os (entries s) = some rs)
    (keep : retainedList m d.five 0 os (entries s)) :
    Timeline diff s ∧ ∃ attached, StoredList m head d.five d.crc 0 rs attached (entries s) := by
  have inv := writerInvariant writer
  exact ⟨inv.1,storedFromWrites trace run keep (orderedRange inv.2.2.1)⟩

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
