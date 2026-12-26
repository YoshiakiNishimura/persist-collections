import Generated.Funs
import MigrationBridge

namespace PersistCollectionsProofKernel.CrashFS
open Aeneas Aeneas.Std Result
open filesystem (Op)
open filesystem.Op
open migration (Command Outcome)

variable {A S : Type}

/-- File bytes or a group of primary files. While dirty we allow any
    persisted fragment, including loss of the entire write. -/
structure Data (A : Type) where
  live : Option A := none
  stable : Option A := none
  dirty : Bool := false

def write (a : A) (f : Data A) : Data A := { f with live := some a, dirty := true }
def fsync (f : Data A) : Data A := ⟨f.live,f.live,false⟩
def afterCrash (f : Data A) (fragment : Option A) :=
  if f.dirty then fragment else f.stable

theorem synced (a : A) (f : Data A) (fragment : Option A) :
    afterCrash (fsync (write a f)) fragment = some a := rfl

/-- A directory entry is atomic at the granularity of one name. A barrier
    establishes which name survives, separately from its inode contents. -/
structure Entry where
  live : Bool := false
  stable : Bool := false

def change (e : Entry) (b : Bool) : Entry := { e with live := b }
def dirsync (e : Entry) : Entry := ⟨e.live,e.live⟩
def survives (e : Entry) (keep : Bool) := if keep then e.live else e.stable

theorem pinned (e : Entry) (keep : Bool) : survives (dirsync e) keep = e.live := by
  cases keep <;> rfl

/-- Two installations and the active selector. A false active entry names
    the original selector inode. A true one names the new inode. -/
structure FS (A : Type) where
  original : A
  oldName : Entry := ⟨true,true⟩
  image : Data A := {}
  files : Entry := {}
  parent : Entry := {}
  selector : Data Bool := {}
  temporary : Bool := false
  active : Entry := {}

def rename (f : FS A) : FS A :=
  if f.temporary then { f with active := change f.active true, temporary := false } else f

def remove (f : FS A) : FS A := { f with oldName := change f.oldName false }

def act (target : A) (f : FS A) : Op → FS A
  | WriteImage => { f with image := write target f.image, files := change f.files true,
                           parent := change f.parent true }
  | VerifyImage => f
  | SyncFiles => { f with image := fsync f.image }
  | SyncImage => { f with files := dirsync f.files }
  | SyncParent => { f with parent := dirsync f.parent }
  | WriteTemp => { f with selector := write true f.selector, temporary := true }
  | SyncTemp => { f with selector := fsync f.selector }
  | Rename => rename f
  | SyncRoot => { f with active := dirsync f.active }
  | Activate => f
  | Remove => remove f
  | SyncRemoval => { f with oldName := dirsync f.oldName }

/-- Independent choices for every unsynced namespace and dirty file.
    No surviving selector or successfully decoded page is assumed. -/
structure Loss (A : Type) where
  kept : Bool
  oldName : Bool
  files : Bool
  parent : Bool
  image : Option A
  selector : Option Bool

def recover (f : FS A) (loss : Loss A) : Option (Bool × A) := do
  let target ← if survives f.active loss.kept then afterCrash f.selector loss.selector else some false
  if target then
    if survives f.files loss.files && survives f.parent loss.parent then
      (afterCrash f.image loss.image).map (fun a => (true,a))
    else none
  else if survives f.oldName loss.oldName then some (false,f.original) else none

def expand : Command → List Op
  | .Copy => [WriteImage]
  | .Verify => [VerifyImage]
  | .Sync => [SyncFiles,SyncImage,SyncParent,WriteTemp,SyncTemp]
  | .Publish => [Rename]
  | .Confirm => [SyncRoot]
  | .Cleanup => [Activate,Remove,SyncRemoval]

def sequence (io : filesystem.Files S) : List Op → S → Result (Bool × S)
  | [],s => ok (true,s)
  | [op],s => io.execute s op
  | op::next::rest,s => do
    let (good,t) ← io.execute s op
    if good then sequence io (next::rest) t else ok (false,t)

/-- The shipping blanket implementation is exactly the short-circuit
    interpreter, including the updated state of a failed primitive. -/
theorem adapter (io : filesystem.Files S) (s : S) (c : Command) :
    (migration.Effects.Blanket io).perform s c = sequence io (expand c) s := by
  cases c <;> rfl

theorem retire (d owned active : Bool) :
    filesystem.retire d owned active = ok (d && owned && !active) := by
  cases d <;> cases owned <;> cases active <;> rfl

def ops := [WriteImage,VerifyImage,SyncFiles,SyncImage,SyncParent,WriteTemp,
  SyncTemp,Rename,SyncRoot,Activate,Remove,SyncRemoval]

def atCut (src dst : A) (k : Nat) :=
  (ops.take k).foldl (act dst) ({original := src} : FS A)

def chosen (k : Nat) (kept : Bool) := if k < 8 then false else if k = 8 then kept else true

theorem complete (src dst : A) (k : Nat) (loss : Loss A) :
    recover (atCut src dst k) loss =
      some (chosen k loss.kept,if chosen k loss.kept then dst else src) := by
  obtain ⟨a,b,c,d,i,s⟩ := loss
  by_cases large : 12 ≤ k
  · have full : ops.take k = ops := List.take_of_length_le (by simpa [ops] using large)
    unfold atCut
    rw [full]
    cases a <;> simp [ops,act,chosen,recover,survives,afterCrash,write,fsync,change,dirsync,rename,remove,show ¬k<8 by omega,show ¬k=8 by omega]
  have h : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases a <;> simp [atCut,ops,act,chosen,recover,survives,afterCrash,write,fsync,change,dirsync,rename,remove]

end PersistCollectionsProofKernel.CrashFS

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.TypedGraph.FileSystemBridge
open Aeneas Aeneas.Std Result PersistCollections
open PersistCollectionsProofKernel.CrashFS
open RepeatedRecoveryCTL RecoveryCTL.Mode
open MigrationCTL (Window Phase Side Media)
open MigrationCTL.Phase
open MigrationBridge (E cut)

theorem expansion : MigrationBridge.program.flatMap CrashFS.expand = CrashFS.ops := rfl

def probe (dst : Media) : filesystem.Files (Nat × FS Media) where
  execute x op := if x.1 = 0 then ok (false,x)
    else ok (true,x.1-1,act dst x.2 op)

def outcome (k : Nat) : migration.Outcome :=
  if k < 8 then .Aborted else if k = 8 then .Uncertain else .Installed

set_option maxHeartbeats 2000000 in
theorem observed (src dst : Media) (k : Nat) (hk : k ≤ 12) :
    migration.run (migration.Effects.Blanket (probe dst)) (k,{original := src}) =
      ok (outcome k,0,atCut src dst k) := by
  have h : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [probe,migration.run,migration.Effects.Blanket.perform,outcome,atCut,CrashFS.ops]

def index (k : Nat) :=
  if k < 2 then k else if k < 7 then 2 else if k < 10 then k-4 else if k < 12 then 5 else 6

def readVersion (w : Window) (f : FS Media) (loss : Loss Media) :=
  (recover f loss).bind fun x => (MigrationCTL.decode x.2).map (Version.mk w.revision)

set_option maxHeartbeats 2000000 in
theorem refines (w : Window) (move : w.update = false) (k : Nat) (hk : k ≤ 12)
    (loss : Loss Media) :
    let d := MigrationCTL.disk w (cut (index k)) loss.kept loss.image
    d.selector = (if chosen k loss.kept then Side.target else Side.source) ∧
    readVersion w (atCut w.src.media w.dst.media k) loss = MigrationCTL.reopenDisk d := by
  dsimp only [readVersion]
  rw [complete,MigrationCTL.diskRead]
  obtain ⟨a,b,c,d,i,s⟩ := loss
  have h : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals cases a <;> simp [chosen,index,cut,MigrationCTL.disk,MigrationCTL.version,
    MigrationCTL.store,move,w.src.read,w.dst.read]

theorem rustRecovery {w : Window} (move : w.update = false) {last}
    (start : RepeatedRecoveryCTL.Trace E (w,pinned,running) last)
    (k : Nat) (hk : k ≤ 12) (loss : Loss Media) :
    ∃ f, migration.run (migration.Effects.Blanket (probe w.dst.media)) (k,{original := w.src.media}) =
        ok (outcome k,0,f) ∧
      AG E (w,cut (index k),running) (guarantee E last) ∧
      ∃ v, readVersion w f loss = some v ∧ v.value.Valid ∧ Above v last ∧
        RepeatedRecoveryCTL.Trace E (w,cut (index k),
          recovered (if chosen k loss.kept then Side.target else Side.source)) last := by
  have bound : index k ≤ 6 := by unfold index; split_ifs <;> omega
  have tr := MigrationBridge.prefixTrace move start _ bound
  refine ⟨_,observed _ _ k hk,MigrationCTL.arbitraryMigrations _ _ tr,?_⟩
  obtain ⟨sel,rd⟩ := refines w move k hk loss
  rw [rd,← sel]
  exact MigrationCTL.diskRecovery w (crashTrace E tr) loss.kept loss.image

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.TypedGraph.FileSystemBridge
