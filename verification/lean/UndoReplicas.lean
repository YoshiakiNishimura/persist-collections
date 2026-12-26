import SectorRecovery

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.TypedGraph.UndoReplicas
open PersistCollections PersistCollections.BPlusTree.Cow
open RepeatedRecoveryCTL RecoveryCTL RecoveryCTL.Mode
open SectorRecovery (HistoryOn Gap noGaps saved restore)
open scoped Classical
noncomputable section

abbrev Slots := List (Option Physical.Bytes)

-- Scan present candidates, counting exact bytes against the original width.
def scan (slots : Slots) : Slots → Option Physical.Bytes
  | [] => none
  | none :: rest => scan slots rest
  | some x :: rest =>
    if slots.length / 2 < slots.count (some x) then some x else scan slots rest

def select (width : Nat) (slots : Slots) :=
  if slots.length = width then scan slots slots else none

theorem disjoint (s : Slots) {x y : Physical.Bytes} (ne : x ≠ y) :
    s.count (some x) + s.count (some y) ≤ s.length := by
  induction s with
  | nil => simp
  | cons z zs ih =>
    by_cases hx : z = some x
    · subst z; simp [ne]; omega
    by_cases hy : z = some y
    · subst z; simp [Ne.symm ne]; omega
    simp [hx,hy]; omega

theorem wins (s : Slots) (x : Physical.Bytes) (maj : s.length / 2 < s.count (some x))
    (rest : Slots) (mem : some x ∈ rest) : scan s rest = some x := by
  induction rest with
  | nil => simp at mem
  | cons a more ih =>
    cases a with
    | none => exact ih (by simpa using mem)
    | some y =>
      by_cases h : x = y
      · subst y; simp [scan,maj]
      have bound := disjoint s h
      have low : ¬ s.length / 2 < s.count (some y) := by omega
      simp only [scan,low,ite_false]
      exact ih (by simpa [h] using mem)

theorem majority {s : Slots} {k : Nat} {x : Physical.Bytes}
    (width : s.length = 2*k+1)
    (budget : s.length - s.count (some x) ≤ k) :
    select (2*k+1) s = some x := by
  simp only [select,width,ite_true]
  apply wins _ _ (by omega)
  by_contra absent
  have := List.count_eq_zero_of_not_mem absent
  omega

theorem refuse {s : Slots} {width : Nat}
    (no : ∀ x : Physical.Bytes, s.count (some x) ≤ width / 2) :
    select width s = none := by
  unfold select
  split
  · rename_i h
    suffices ∀ rest, scan s rest = none from this s
    intro rest
    induction rest with
    | nil => rfl
    | cons a more ih =>
      cases a with
      | none => exact ih
      | some y => simp [scan,h,not_lt.mpr (no y),ih]
  · rfl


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
