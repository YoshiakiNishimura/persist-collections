import StrategyWrites
import FileSystem

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.TypedGraph.SectorRecovery
open PersistCollections PersistCollections.BPlusTree.Cow
open RepeatedRecoveryCTL RecoveryCTL RecoveryCTL.Mode
open scoped Classical
noncomputable section

abbrev Gap := Nat → Nat → Prop
def hole (g : Gap) (i : Nat) := ∃ a b, g a b ∧ a ≤ i ∧ i < b
def sector (i : Nat) := i / 4096
def crosses (i b : Nat) := sector i = sector b ∧ b % 4096 ≠ 0
def saved (n : Nat) (g : Gap) (i : Nat) :=
  crosses i n ∨ ∃ a b, g a b ∧ (crosses i a ∨ crosses i b)
def touched (n : Nat) (g : Gap) (i : Nat) :=
  ∃ j, sector i = sector j ∧ (n ≤ j ∨ hole g j)

theorem boundary {i n : Nat} {g : Gap} (lt : i < n) (dirty : touched n g i)
    (live : ¬ hole g i) : saved n g i := by
  obtain ⟨j,same,h⟩ := dirty
  unfold sector at same
  rcases h with endPos | ⟨a,b,gap,lo,hi⟩
  · left; unfold crosses sector; omega
  right
  refine ⟨a,b,gap,?_⟩
  have out : i < a ∨ b ≤ i := by
    by_contra h
    exact live ⟨a,b,gap,by omega,by omega⟩
  unfold crosses sector
  rcases out with h|h
  · left; omega
  · right; omega

/-- Independent choices for each sector. An arbitrary byte function
    includes mixtures of old/new data and unrelated damaged bytes. -/
inductive Fault where
  | old
  | persisted
  | zero
  | corrupt (byte : Nat → UInt8)

def effect (f : Fault) (i : Nat) (prior next : UInt8) : UInt8 :=
  match f with
  | .old => prior
  | .persisted => next
  | .zero => 0
  | .corrupt byte => byte i

/-- One initial crash followed by any finite number of interrupted repairs.
    Recovery writes only saved sectors. The journal itself is immutable. -/
inductive HistoryOn (old : Physical.Bytes) (g : Gap) : (Nat → UInt8) → Prop where
  | crash (next : Nat → UInt8) (f : Nat → Fault) :
      HistoryOn old g (fun i => if touched old.length g i
        then effect (f (sector i)) i (old[i]?.getD 0) (next i) else old[i]?.getD 0)
  | retry {prev} (h : HistoryOn old g prev) (f : Nat → Fault) :
      HistoryOn old g (fun i => if saved old.length g i
        then effect (f (sector i)) i (prev i) (old[i]?.getD 0) else prev i)

def restore (old : Physical.Bytes) (g : Gap) (disk : Nat → UInt8) : Physical.Bytes :=
  List.ofFn fun i : Fin old.length =>
    if saved old.length g i.val then old[i.val] else disk i.val

variable {old : Physical.Bytes} {g : Gap} {disk : Nat → UInt8}

theorem repaired (h : HistoryOn old g disk) :
    Physical.Torn (hole g) old (restore old g disk) := by
  constructor
  · simp [restore]
  intro i live
  by_cases lt : i < old.length
  · have keep : ¬ saved old.length g i → disk i = old[i]?.getD 0 := by
      intro no
      induction h with
      | crash next f => simp [show ¬ touched old.length g i from fun t => no (boundary lt t live)]
      | retry h f ih => simp [no,ih]
    by_cases yes : saved old.length g i
    · simp [restore,lt,yes]
    · simp [restore,lt,yes,keep yes]
  · simp [restore,lt]


def noGaps : Gap := fun _ _ => False

theorem exactUndo (h : HistoryOn old noGaps disk) : restore old noGaps disk = old := by
  apply List.ext_getElem?
  intro i
  exact ((repaired h).outside i (by simp [hole,noGaps])).symm

/-- No attempt to parse arbitrary, possibly well-formed garbage. Replay
    sees the previous verified log, including its original final sector. -/
theorem walUndo {a : Wal.Input} {floor}
    (tr : Trace Log.engine (a,Wal.Phase.writing,running) floor)
    (h : HistoryOn old noGaps disk) (decode : Physical.Bytes → Option State)
    (prior : decode old = some a.old) :
    decode (restore old noGaps disk) = some a.old ∧
    StrategyWrites.Safe Log.engine a .writing .prior floor := by
  rw [exactUndo h]
  exact ⟨prior,StrategyWrites.bridge _ tr .prior (by simp [Log.engine,Wal.protocol,Wal.cuts])⟩

/-- Once data is durable but unlink is still uncertain the disk either
    replays the undo file or retains the entire new frame. -/
theorem walUnlink {a : Wal.Input} {floor} {bs}
    (tr : Trace Log.engine (a,Wal.Phase.writing,running) floor)
    (r : StrategyWrites.Run bs) (done : r.success = true) (undo : Bool) :
    StrategyWrites.raw r.out = StrategyWrites.raw (ByteWrite.payload bs) ∧
    StrategyWrites.Safe Log.engine a .pending (if undo then .prior else .full) floor := by
  have pending := StrategyWrites.step Log.engine tr Wal.Phase.pending
    (by simp [Log.engine,Wal.protocol]) rfl (by simp [Log.engine])
  refine ⟨((StrategyWrites.bytes r).1 done).2,StrategyWrites.bridge _ pending _ ?_⟩
  cases undo <;> simp [Log.engine,Wal.protocol,Wal.cuts]

/-- Trim irrelevant physical suffixes before invoking the protected-frame
    theorem. The actual page file may contain abandoned appends. -/
theorem cowUndo {a : CowCTL.Window} {floor}
    (tr : Trace Tree.engine (a,CowCTL.Phase.writing,running) floor)
    (suffix : Physical.Bytes) (h : HistoryOn (a.image.durable ++ suffix) g disk)
    (free : Physical.Free a.codec a.base a.image (hole g))
    (v : Generation) (hv : v ∈ a.base.candidates) :
    StrategyWrites.Safe Tree.engine a .writing v floor ∧
    (Physical.load a.codec (restore (a.image.durable ++ suffix) g disk)
      (a.image.roots v.number)).map View.contents = some v.view.contents := by
  let fixed := restore (a.image.durable ++ suffix) g disk
  have torn := repaired h
  have len : a.image.durable.length ≤ fixed.length := by
    unfold fixed
    rw [torn.length,List.length_append]
    omega
  have preTorn : Physical.Torn (hole g) a.image.durable (fixed.take a.image.durable.length) := by
    constructor
    · simp [List.length_take,len]
    intro i outside
    by_cases hi : i < a.image.durable.length
    · rw [List.getElem?_take_of_lt hi,← List.getElem?_append_left (l₂ := suffix) hi]
      exact torn.outside i outside
    · simp [hi]
  have backed := Physical.torn_backed a.prior.invariant.2 free preTorn
  have read := (backed v hv).2 (fixed.drop a.image.durable.length)
  simp only [List.take_append_drop] at read
  exact ⟨StrategyWrites.bridge _ tr v hv,read⟩


/-- Arbitrary sector persistence on a private inode. It is reachable by
    the public name only after file sync and atomic replacement. -/
def staged (xs : Physical.Bytes) (f : Nat → Fault) : Physical.Bytes :=
  List.ofFn fun i : Fin xs.length => effect (f (sector i.val)) i.val 0 xs[i.val]

def publicFile (prior temp : Physical.Bytes) (renamed kept : Bool) :=
  if renamed && kept then temp else prior

theorem snapshot {a : Snapshot.Window} {floor} {bs}
    (tr : Trace Snapshot.engine (a,Snap.Phase.writing,running) floor)
    (r : StrategyWrites.Run bs) (fileSync rename kept : Bool) (f : Nat → Fault)
    (encoded : StrategyWrites.raw (ByteWrite.payload bs) = a.input.codec.encode a.input.fresh) :
    let data := StrategyWrites.raw r.out
    let tmp := if fileSync then data else staged data f
    let publish := r.success && (fileSync && rename)
    let cut : Persistence.Cut := if publish then .renamed kept else .writing
    publicFile (a.input.codec.encode a.input.old) tmp publish kept =
      (Persistence.files a.input.codec a.input.old a.input.fresh a.input.written cut).1 ∧
    StrategyWrites.Safe Snapshot.engine a (if publish then Snap.Phase.rename else .writing) cut floor := by
  have h := StrategyWrites.snapshot tr r (fileSync && rename) kept encoded
  cases fileSync <;> simpa [publicFile] using h

/-- Retirement is ordered after data sync. A power cut during directory
    sync can select either durable directory image. -/
inductive Stage where
  | preparing | writing | synced | unlinking | acknowledged

def hasUndo (phase : Stage) (kept : Bool) :=
  match phase with
  | .preparing | .acknowledged => false
  | .writing | .synced => true
  | .unlinking => kept

def durable (phase : Stage) : Bool :=
  match phase with
  | .preparing | .writing => false
  | _ => true

def reopen (phase : Stage) (kept : Bool) (prior fresh : Physical.Bytes)
    (damaged : Nat → UInt8) :=
  if hasUndo phase kept then restore prior noGaps damaged
  else if durable phase then fresh else prior

-- begin_with pins the log name and publishes undo before appending.
-- File sync changes data only. Any continuation, including retirement
-- and crashes at any later cut, sees the same two directory entries.
open PersistCollectionsProofKernel.CrashFS in
theorem walStableNames {A R : Type} (logName undoName : Entry)
    (before : Data A) (frames : A) (fragment : Option A)
    (continueWith : Entry → Entry → Data A → R) :
    let log := dirsync logName
    let undo := dirsync undoName
    let data := fsync (write frames before)
    afterCrash data fragment = some frames ∧
      continueWith (dirsync log) (dirsync undo) data = continueWith log undo data := by
  exact ⟨synced frames before fragment, rfl⟩

theorem walProtocol {a : Wal.Input} {floor}
    (tr : Trace Log.engine (a,Wal.Phase.writing,running) floor)
    {bs} (r : StrategyWrites.Run bs) (p : Stage) (kept : Bool)
    (gate : durable p → r.success = true)
    (h : HistoryOn old noGaps disk) :
    let newLog := old ++ StrategyWrites.raw (ByteWrite.payload bs)
    let actual := reopen p kept old (old ++ StrategyWrites.raw r.out) disk
    (actual = old ∧ StrategyWrites.Safe Log.engine a .writing .prior floor ∧ p ≠ .acknowledged) ∨
    (actual = newLog ∧
      (if p = .acknowledged then StrategyWrites.Safe Log.engine a .synced .full (Log.fresh a)
       else StrategyWrites.Safe Log.engine a .pending .full floor)) := by
  intro newLog actual
  have prior := StrategyWrites.bridge _ tr Wal.Disk.prior (by simp [Log.engine,Wal.protocol,Wal.cuts])
  by_cases useNew : durable p = true ∧ hasUndo p kept = false
  · right
    have done := gate useNew.1
    constructor
    · simp [actual,newLog,reopen,useNew.1,useNew.2,((StrategyWrites.bytes r).1 done).2]
    split
    · exact (StrategyWrites.walSync tr r done).2
    · exact (walUnlink tr r done false).2
  · left
    refine ⟨?_,prior,?_⟩
    · cases p <;> cases kept <;> simp_all [actual,reopen,durable,hasUndo,exactUndo h]
    · intro eq; subst p; exact useNew ⟨rfl,rfl⟩


/-- Relate the set used in the proof to the aligned offset and the
    possibly short last read in the Unix journal writer. -/
theorem savedRange (n i b : Nat) (lt : i < n) :
    crosses i b ↔
    let start := b - b % 4096
    b % 4096 ≠ 0 ∧ start ≤ i ∧ i < start + min 4096 (n - start) := by
  unfold crosses sector
  dsimp
  omega

-- A shared descriptor may include a torn suffix beyond the replayed
-- prefix. A bounded positional capture never includes those extra bytes.
theorem sharedCapture (old tail : Physical.Bytes) (start count : Nat)
    (bound : start + count ≤ old.length) :
    ((old ++ tail).drop start).take count = (old.drop start).take count ∧
      (old ++ tail).take old.length = old := by
  have eq : (old ++ tail).take old.length = old := by simp
  refine ⟨?_, eq⟩
  have h := congrArg (fun xs => (xs.drop start).take count) eq
  simp only [List.drop_take, List.take_take, Nat.min_eq_left (show count ≤ old.length - start by omega)] at h
  exact h

/-- Root publication is ordered after journal retirement. For the dirty
    branch use the repaired file, including any abandoned suffix. Once
    the root can change, the existing tree window supplies its durable
    layout and all allowed roots on both sides of directory sync. -/
theorem cowProtocol {a : CowCTL.Window} {floor}
    (tr : Trace Tree.engine (a,CowCTL.Phase.writing,running) floor)
    (suffix : Physical.Bytes) (h : HistoryOn (a.image.durable ++ suffix) g disk)
    (free : Physical.Free a.codec a.base a.image (hole g)) :
    (∀ v ∈ a.base.candidates,
      StrategyWrites.Safe Tree.engine a .writing v floor ∧
      (Physical.load a.codec (restore (a.image.durable ++ suffix) g disk)
        (a.image.roots v.number)).map View.contents = some v.view.contents) ∧
    (∀ v ∈ (CowCTL.hist a .renamed).candidates,
      StrategyWrites.Safe Tree.engine a .renamed v floor) ∧
    (∀ v ∈ (CowCTL.hist a .confirmed).candidates,
      StrategyWrites.Safe Tree.engine a .confirmed v (Tree.floor a .confirmed)) := by
  have mem : ∀ q, q ∈ (Tree.engine.protocol a).phases := by
    intro q; cases q <;> simp [Tree.engine,RecoveryCTL.cow,CowCTL.phases]
  have written := StrategyWrites.step Tree.engine tr .written (mem _) rfl (by simp [Tree.engine])
  have synced := StrategyWrites.step Tree.engine written .synced (mem _) rfl (by simp [Tree.engine])
  have renamed := StrategyWrites.step Tree.engine synced .renamed (mem _) rfl (by simp [Tree.engine])
  have finish := confirmTrace Tree.engine renamed (q := .confirmed) (mem _) rfl (by simp [Tree.engine])
  exact ⟨cowUndo tr suffix h free,fun v hv => StrategyWrites.bridge _ renamed v hv,
    fun v hv => StrategyWrites.bridge _ finish v hv⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.TypedGraph.SectorRecovery
