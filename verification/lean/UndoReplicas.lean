import Replication
import SectorRecovery

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.TypedGraph.UndoReplicas
open PersistCollections PersistCollections.BPlusTree.Cow
open RepeatedRecoveryCTL RecoveryCTL RecoveryCTL.Mode
open SectorRecovery (HistoryOn Gap noGaps saved restore)
open scoped Classical
noncomputable section

open Replication (Slots select majority)

/-- Only the old length and boundary bytes need to be encoded. -/
structure Journal where
  len : Nat
  byte : Nat → Option UInt8

def capture (old : Physical.Bytes) (g : Gap) : Journal :=
  ⟨old.length,fun i => if saved old.length g i then old[i]? else none⟩

def patch (j : Journal) (disk : Nat → UInt8) : Physical.Bytes :=
  List.ofFn fun i : Fin j.len => (j.byte i.val).getD (disk i.val)

structure Replicas (old : Physical.Bytes) (g : Gap) where
  k : Nat
  slots : Slots
  expected : Physical.Bytes
  decode : Physical.Bytes → Option Journal
  width : slots.length = 2*k+1
  budget : slots.length - slots.count (some expected) ≤ k
  codec : decode expected = some (capture old g)

variable {old : Physical.Bytes} {g : Gap} {disk : Nat → UInt8}

def recover (r : Replicas old g) (d : Nat → UInt8) :=
  ((select (2*r.k+1) r.slots).bind r.decode).map (fun j => patch j d)

theorem recover_eq (r : Replicas old g) (d : Nat → UInt8) :
    recover r d = some (restore old g d) := by
  unfold recover
  rw [majority r.width r.budget,Option.bind_some,r.codec,Option.map_some]
  congr 1
  unfold patch capture restore
  dsimp
  congr 1
  funext i
  split <;> simp_all

theorem wal {a : Wal.Input} {floor}
    (tr : Trace Log.engine (a,Wal.Phase.writing,running) floor)
    (r : Replicas old noGaps) (h : HistoryOn old noGaps disk)
    (decode : Physical.Bytes → Option State) (prior : decode old = some a.old) :
    (recover r disk).bind decode = some a.old ∧
    StrategyWrites.Safe Log.engine a .writing .prior floor := by
  rw [recover_eq,Option.bind_some]
  exact SectorRecovery.walUndo tr h decode prior

theorem cow {a : CowCTL.Window} {floor}
    (tr : Trace Tree.engine (a,CowCTL.Phase.writing,running) floor)
    (suffix : Physical.Bytes) (r : Replicas (a.image.durable ++ suffix) g)
    (h : HistoryOn (a.image.durable ++ suffix) g disk)
    (free : Physical.Free a.codec a.base a.image (SectorRecovery.hole g))
    (v : Generation) (hv : v ∈ a.base.candidates) :
    StrategyWrites.Safe Tree.engine a .writing v floor ∧
    ((recover r disk).bind fun file => Physical.load a.codec file
      (a.image.roots v.number)).map View.contents = some v.view.contents := by
  rw [recover_eq,Option.bind_some]
  exact SectorRecovery.cowUndo tr suffix h free v hv


open SectorRecovery (Stage hasUndo durable)

/-- Only the active name participates in recovery. Directory publication
    and retirement are atomic. Staged and retired copies cannot vote. -/
def restart (r : Replicas old noGaps) (p : Stage) (kept : Bool)
    (fresh : Physical.Bytes) (d : Nat → UInt8) :=
  if hasUndo p kept then recover r d else some (if durable p then fresh else old)

-- Private file syncs can complete in any order. A missing completion
-- is not a permutation; a failure blocks the directory publication gate.
theorem syncOrder (slots completed : List Nat) (success : Nat → Bool)
    (joined : completed.Perm slots) :
    completed.all success = true ↔ ∀ i ∈ slots, success i = true := by
  rw [List.all_eq_true]
  exact ⟨fun h i hi => h i (joined.mem_iff.mpr hi),
    fun h i hi => h i (joined.mem_iff.mp hi)⟩

-- A fresh batch channel receives at most one reply per dispatched job.
-- A missing response prevents publication even if all replies succeeded.
theorem allResponses (slots localDone replies missing : List Nat) (success : Nat → Bool)
    (accounted : (localDone ++ replies ++ missing).Perm slots)
    (count : localDone.length + replies.length = slots.length) :
    (localDone ++ replies).all success = true ↔ ∀ i ∈ slots, success i = true := by
  have h := accounted.length_eq
  simp only [List.length_append] at h
  have empty : missing = [] := List.eq_nil_of_length_eq_zero (by omega)
  apply syncOrder
  simpa [empty] using accounted

theorem privateStage (r : Replicas old noGaps) (kept : Bool)
    (fresh : Physical.Bytes) (d : Nat → UInt8) :
    restart r .preparing kept fresh d = some old := by
  simp [restart, hasUndo, durable]

theorem refinement (r : Replicas old noGaps) (p : Stage) (kept : Bool)
    (fresh : Physical.Bytes) (d : Nat → UInt8) :
    restart r p kept fresh d = some (SectorRecovery.reopen p kept old fresh d) := by
  unfold restart SectorRecovery.reopen
  split <;> simp [recover_eq]

theorem protocol {a : Wal.Input} {floor} {bs}
    (tr : Trace Log.engine (a,Wal.Phase.writing,running) floor)
    (r : Replicas old noGaps) (run : StrategyWrites.Run bs) (p : Stage) (kept : Bool)
    (gate : durable p → run.success = true) (h : HistoryOn old noGaps disk) :
    let result := restart r p kept (old ++ StrategyWrites.raw run.out) disk
    (result = some old ∧ StrategyWrites.Safe Log.engine a .writing .prior floor ∧
      p ≠ .acknowledged) ∨
    (result = some (old ++ StrategyWrites.raw (ByteWrite.payload bs)) ∧
      (if p = .acknowledged then StrategyWrites.Safe Log.engine a .synced .full (Log.fresh a)
       else StrategyWrites.Safe Log.engine a .pending .full floor)) := by
  simpa only [refinement,Option.some.injEq] using
    SectorRecovery.walProtocol tr run p kept gate h

/-- The intact slots need not have the same indices on repeated restarts. -/
theorem retry (r r' : Replicas old g) (d : Nat → UInt8) :
    recover r d = recover r' d := by rw [recover_eq,recover_eq]

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.TypedGraph.UndoReplicas
