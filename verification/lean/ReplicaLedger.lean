import ReplicaBatch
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

def tagged (xs : List (Backed diff)) : Pins := xs.map (fun p => ⟨diff,p⟩)

structure Ledger (diff : Bool) where
  now : Backed diff
  pending : List (Backed diff)
  readers : Pins
  valid : FitsPins now (tagged pending ++ readers)

def Ledger.inventory (s : Ledger diff) : Inventory diff :=
  ⟨s.now,tagged s.pending ++ s.readers,s.valid⟩

def eligible (s : Ledger diff) (identity : Gen → DirKey) (c : Sweep) (p : Backed diff) :=
  decide (p.world.round.head.val < s.now.world.round.head.val ∧
    c.old = identity (roundGen diff p.world.round) ∧
    c.active = identity (roundGen diff s.now.world.round)) &&
    canRelease p.world s.now.world c.old c.actual

def retry (s : Ledger diff) (identity : Gen → DirKey) (c : Sweep) (i : Nat) : Ledger diff :=
  if ∃ p, s.pending[i]? = some p ∧ eligible s identity c p = true then
    { s with
      pending := s.pending.eraseIdx i
      valid := by
        intro q hq
        apply s.valid
        rcases List.mem_append.mp hq with prev|reader
        · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp prev
          exact List.mem_append_left _ (List.mem_map.mpr
            ⟨v,List.mem_of_mem_eraseIdx hv,rfl⟩)
        · exact List.mem_append_right _ reader }
  else s

theorem retrySpec (s : Ledger diff) (identity : Gen → DirKey) (c : Sweep) (i : Nat) :
    let t := retry s identity c i
    t.now = s.now ∧ t.readers = s.readers ∧
    (t = s ∨ (t.pending = s.pending.eraseIdx i ∧ t.pending.length + 1 = s.pending.length ∧
      c.actual = some c.old ∧ c.old ≠ c.active ∧ c.post.named = none ∧
      c.post.dirs c.old = (fun _ => none) ∧
      ∃ p, s.pending[i]? = some p ∧ p.world.round.head.val < s.now.world.round.head.val ∧
        roundGen diff p.world.round ∉ s.now.world.generations ∧
        c.old = identity (roundGen diff p.world.round) ∧
        c.active = identity (roundGen diff s.now.world.round))) := by
  unfold retry
  split
  next h =>
    obtain ⟨p,hit,pass⟩ := h
    simp only [eligible,canRelease,Bool.and_eq_true,decide_eq_true_eq] at pass
    obtain ⟨⟨older,old,active⟩,actual,missing⟩ := pass
    obtain ⟨ne,gone,empty⟩ := (detachFrame c.trace).2 actual
    have bound : i < s.pending.length := (List.getElem?_eq_some_iff.mp hit).choose
    exact ⟨rfl,rfl,.inr ⟨rfl,by simp [List.length_eraseIdx,bound]; omega,
      actual,ne,gone,empty,p,hit,older,missing,old,active⟩⟩
  next => exact ⟨rfl,rfl,.inl rfl⟩

theorem retryBlocked (s : Ledger diff) (identity : Gen → DirKey) (c : Sweep) (i : Nat)
    (fail : c.actual ≠ some c.old ∨ ∀ p, s.pending[i]? = some p →
      roundGen diff p.world.round ∈ s.now.world.generations) :
    retry s identity c i = s := by
  rcases (retrySpec s identity c i).2.2 with eq|⟨_,_,actual,_,_,_,p,hit,_,gone,_⟩
  · exact eq
  · exact False.elim (fail.elim (· actual) (fun listed => gone (listed p hit)))

theorem readerGuard (s : Ledger diff) (identity : Gen → DirKey) (c : Sweep) (i : Nat)
    (k : Nat) (v : Item) {p} (reader : p ∈ s.readers) (held : k ∈ footprint p.2.image) :
    let t := retry s identity c i
    recycle t.inventory.all t.now.image.base.bytes (k,v) = t.now.image.base.bytes := by
  intro t
  apply sharedBlocked _ _ _ _ (s := p) _ held
  have same : t.readers = s.readers := (retrySpec s identity c i).2.1
  exact List.mem_cons_of_mem _ (List.mem_append_right _ (same.symm ▸ reader : p ∈ t.readers))

theorem ledgerFree (s : Ledger diff) (k : Nat) :
    available s.inventory.all k = true ↔
      k ∉ footprint s.now.image ∧
      (∀ p ∈ s.pending, k ∉ footprint p.image) ∧ available s.readers k = true := by
  rw [availableSpec,availableSpec]
  constructor
  · intro h
    exact ⟨h _ List.mem_cons_self,fun p hp => h ⟨diff,p⟩ (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_map.mpr ⟨p,hp,rfl⟩))),
      fun p hp => h p (List.mem_cons_of_mem _ (List.mem_append_right _ hp))⟩
  · rintro ⟨now,pending,readers⟩ p hp
    rcases List.mem_cons.mp hp with rfl|tail
    · exact now
    rcases List.mem_append.mp tail with prev|reader
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp prev
      exact pending v hv
    · exact readers p reader

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
