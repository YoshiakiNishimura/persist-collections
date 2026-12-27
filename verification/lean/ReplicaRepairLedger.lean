import ReplicaDamagedRepair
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

namespace Reopened
variable {diff : Bool}

-- The public reply, not the session watermark, advances this ledger.
def replied : Event → Bool
  | none => false
  | some (r,tag) => (returnsError r tag).isNone

def recordAck (last : Nat) (row : Event × Nat) :=
  if replied row.1 then row.2 else last

def receipt (old : Nat) (row : Event × Nat) : Prop :=
  old ≤ row.2 ∧ row.2 ≤ old + 1 ∧
  (replied row.1 = true → row.2 = old + 1) ∧
  (row.2 = old + 1 → replied row.1 = false → row.1 = some (.Uncertain,some .SyncParent))

theorem worldReplySpec {w : World diff} {a fits e u}
    (obs : WorldObservation w a fits e u) :
    receipt w.round.head.val (e,u.round.head.val) := by
  unfold WorldObservation at obs
  cases alloc : cachedNext (roundGen diff w.round) false <;> rw [alloc] at obs
  · cases e with
    | none => rw [obs.2]; simp [receipt,replied]
    | some _ => contradiction
  · rename_i head
    have cache := (crashInvariant w.history).2.1
    have inc := (nextSpec (cacheInvariant cache).1).2 head
      (by rw [cachedEq ((cacheInvariant cache).2 rfl),alloc])
    cases e with
    | none => contradiction
    | some pair =>
      obtain ⟨r,tag⟩ := pair
      simp only at obs
      obtain ⟨_,out,_,num,_⟩ := obs
      rw [num,inc,← out]
      cases tag with
      | none => simp [receipt,replied,returnsError,tagOutcome,firstVisible]
      | some op =>
        cases op <;> cases a.kept <;>
          simp [receipt,replied,returnsError,tagOutcome,firstVisible]

theorem replySpec {s : Damaged diff} {a fits e u}
    (obs : RepairObservation s a fits e u) :
    receipt s.recovered.round.head.val (e,u.round.head.val) := worldReplySpec obs

inductive Receipts : Nat → List (Event × Nat) → Nat → Prop where
  | nil {n} : Receipts n [] n
  | cons {n row xs m} : receipt n row → Receipts row.2 xs m → Receipts n (row::xs) m

theorem ledgerBounds {n xs m} (run : Receipts n xs m) (last : Nat) (prior : last ≤ n) :
    last ≤ xs.foldl recordAck last ∧ xs.foldl recordAck last ≤ m ∧
    n ≤ m ∧ m ≤ n + xs.length := by
  induction run generalizing last with
  | nil => simp [prior]
  | @cons n row xs m step _ ih =>
    have low : last ≤ recordAck last row := by
      unfold recordAck; split; exacts [le_trans prior step.1,le_rfl]
    have high : recordAck last row ≤ row.2 := by
      unfold recordAck; split; exacts [le_rfl,le_trans prior step.1]
    obtain ⟨a,b,c,d⟩ := ih _ high
    simp only [List.foldl_cons,List.length_cons]
    obtain ⟨h,j,_⟩ := step
    exact ⟨le_trans low a,b,le_trans h c,by omega⟩

theorem exactLedger (xs : List (Event × Nat)) (last : Nat) :
    xs.foldl recordAck last =
      ((xs.filter (fun row => replied row.1)).getLast?.map Prod.snd).getD last := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    cases h : replied x.1 <;> simp [List.foldl_append,recordAck,h,ih]

theorem repairWithLedger (s : Damaged diff) (a : UpdateAfter s) (last : Nat)
    (prior : last ≤ s.recovered.round.head.val) :
    ∃ e u, RepairObservation s a (worldBufferBound s.recovered) e u ∧
      readsImage u s.origin.world.round.bytes ∧
      AG (machine diff) (point u) (guarantee (machine diff) (version s.recovered)) ∧
      let next := recordAck last (e,u.round.head.val)
      last ≤ next ∧ next ≤ u.round.head.val ∧
      (replied e = true → next = s.recovered.round.head.val + 1) ∧
      (replied e = false → next = last) := by
  obtain ⟨e,u,obs,reading,_,ctl⟩ := damagedRepair s a
  obtain ⟨inc,_,confirmed,_⟩ := replySpec obs
  refine ⟨e,u,obs,reading,ctl,?_⟩
  have le : last ≤ u.round.head.val := le_trans prior inc
  cases h : replied e with
  | false => simp [recordAck,h,le]
  | true => simp [recordAck,h,le]; exact confirmed h

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
