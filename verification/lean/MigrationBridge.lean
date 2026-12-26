import MigrationCTL

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.TypedGraph.MigrationBridge
open Aeneas Aeneas.Std Result PersistCollections
open migration (Command Outcome)
open migration.Command
open RepeatedRecoveryCTL RecoveryCTL.Mode
open MigrationCTL (Window Phase Side)
open MigrationCTL.Phase

abbrev Word := Std.U64
abbrev Rows := List (Word × String)
def scan : migration.Rows Rows String where
  next_row
    | [] => ok (none,[])
    | a::xs => ok (some a,xs)
  equal a b := ok (decide (a = b))

def unpack (xs : Rows) : List Row := xs.map fun x => ⟨x.1.val,x.2⟩

theorem compareRows (xs ys : Rows) :
    migration.matches_loop scan xs ys = ok (decide (unpack xs = unpack ys)) := by
  induction xs generalizing ys with
  | nil =>
    unfold migration.matches_loop
    rw [loop]
    cases ys <;> simp [migration.matches_loop.body,scan,unpack]
  | cons x xs ih =>
    obtain ⟨i,a⟩ := x
    unfold migration.matches_loop
    rw [loop]
    cases ys with
    | nil => simp [migration.matches_loop.body,scan,unpack]
    | cons y ys =>
      obtain ⟨j,b⟩ := y
      by_cases ids : i = j
      · subst j
        by_cases texts : a = b
        · subst b
          have step : migration.matches_loop.body scan ((i,a)::xs) ((i,a)::ys) =
              ok (ControlFlow.cont (xs,ys)) := by simp [migration.matches_loop.body,scan]
          simp only [step,bind_ok]
          have eq : unpack ((i,a)::xs) = unpack ((i,a)::ys) ↔ unpack xs = unpack ys := by simp [unpack]
          rw [decide_eq_decide.mpr eq]
          exact ih ys
        · simp [migration.matches_loop.body,scan,texts,unpack]
      · have ne : i.val ≠ j.val := fun eq => ids (UScalar.eq_of_val_eq eq)
        simp [migration.matches_loop.body,scan,ne,unpack]

def state (n : Word) (xs : Rows) : State := ⟨unpack xs,n.val⟩

theorem verify (i j : Word) (xs ys : Rows) :
    migration.matches scan i j xs ys = ok (decide (state i xs = state j ys)) := by
  by_cases h : i = j
  · subst j; simp [migration.matches,state,compareRows]
  · have ne : i.val ≠ j.val := fun eq => h (UScalar.eq_of_val_eq eq)
    simp [migration.matches,h,ne,state]

variable {S : Type}

/-- Independent list interpreter. Before publication a failed command
    aborts. The barrier can leave two candidates. Cleanup is best effort. -/
def drive (io : migration.Effects S) : List Command → S → Result (Outcome × S)
  | [], s => ok (.Installed,s)
  | c::cs,s => do
    let (success,t) ← io.perform s c
    match c with
    | .Cleanup => drive io cs t
    | .Confirm => if success then drive io cs t else ok (.Uncertain,t)
    | _ => if success then drive io cs t else ok (.Aborted,t)

def program := [Copy,Verify,Sync,Publish,Confirm,Cleanup]

theorem driver (io : migration.Effects S) (s : S) :
    migration.run io s = drive io program s := by
  rfl

/-- Observe successful effects. A failed cleanup leaves the durable target
    active. The command adapter may report either cleanup result. -/
def record (step : S → Command → Bool × S) : migration.Effects (S × List Command) where
  perform x c :=
    let (success,t) := step x.1 c
    ok (success,t,if success then x.2 ++ [c] else x.2)

def status : Nat → Outcome
  | 0 | 1 | 2 | 3 => .Aborted
  | 4 => .Uncertain
  | _ => .Installed

theorem recorded (step : S → Command → Bool × S) (s : S) :
    ∃ n ≤ 6, ∃ t, migration.run (record step) (s,[]) =
      ok (status n,t,program.take n) := by
  obtain ⟨b,a,h⟩ : ∃ b t, step s Copy = (b,t) := ⟨_,_,rfl⟩
  cases b
  · exact ⟨0,by decide,a,by simp [migration.run,record,h,status]⟩
  obtain ⟨b,d,k⟩ : ∃ b t, step a Verify = (b,t) := ⟨_,_,rfl⟩
  cases b
  · exact ⟨1,by decide,d,by simp [migration.run,record,h,k,status,program]⟩
  obtain ⟨b,f,l⟩ : ∃ b t, step d Sync = (b,t) := ⟨_,_,rfl⟩
  cases b
  · exact ⟨2,by decide,f,by simp [migration.run,record,h,k,l,status,program]⟩
  obtain ⟨b,g,m⟩ : ∃ b t, step f Publish = (b,t) := ⟨_,_,rfl⟩
  cases b
  · exact ⟨3,by decide,g,by simp [migration.run,record,h,k,l,m,status,program]⟩
  obtain ⟨b,i,o⟩ : ∃ b t, step g Confirm = (b,t) := ⟨_,_,rfl⟩
  cases b
  · exact ⟨4,by decide,i,by simp [migration.run,record,h,k,l,m,o,status,program]⟩
  obtain ⟨b,j,r⟩ : ∃ b t, step i Cleanup = (b,t) := ⟨_,_,rfl⟩
  cases b
  · exact ⟨5,by decide,j,by simp [migration.run,record,h,k,l,m,o,r,status,program]⟩
  · exact ⟨6,by decide,j,by simp [migration.run,record,h,k,l,m,o,r,status,program]⟩

def cut : Nat → Phase
  | 0 => pinned
  | 1 => copying
  | 2 => validated
  | 3 => synced
  | 4 => switching
  | 5 => activated
  | _ => cleanup

def phase : Command → Phase
  | Copy => copying
  | Verify => validated
  | Sync => synced
  | Publish => switching
  | Confirm => activated
  | Cleanup => cleanup

theorem phaseTrace (w : Window) (move : w.update = false) (n : Nat) (hn : n < 6) :
    MigrationCTL.advance w (cut n) = some (cut (n+1)) ∧
    program[n]?.map phase = some (cut (n+1)) ∧ cut (n+1) ≠ committed := by
  have : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [cut,MigrationCTL.advance,move,program,phase]

noncomputable abbrev E := MigrationCTL.engine

theorem prefixTrace {w : Window} (move : w.update = false) {last}
    (start : RepeatedRecoveryCTL.Trace E (w,pinned,running) last) (n : Nat) (hn : n ≤ 6) :
    RepeatedRecoveryCTL.Trace E (w,cut n,running) last := by
  induction n with
  | zero => exact start
  | succ n ih =>
    obtain ⟨a,_,ne⟩ := phaseTrace w move n hn
    have mem : ∀ p, p ∈ (MigrationCTL.protocol w).phases := by
      intro p; cases p <;> simp [MigrationCTL.protocol]
    have edge := RecoveryCTL.canAdvance (MigrationCTL.protocol w) _ _ (mem _) (mem _) a
    have next := RepeatedRecoveryCTL.Trace.more (ih (by omega))
      (show Step E (w,cut n,running) (w,cut (n+1),running) from .localEdge edge)
    simpa [ack,E,MigrationCTL.engine,ne] using next

def Protected (w : Window) (last : Version State) (p : Phase) :=
  AG E (w,p,running) (guarantee E last) ∧
  ∀ kept junk, let d := MigrationCTL.disk w p kept junk
    ∃ v, MigrationCTL.reopenDisk d = some v ∧ v.value.Valid ∧ Above v last ∧
      RepeatedRecoveryCTL.Trace E (w,p,recovered d.selector) last

theorem prefixes {w : Window} (move : w.update = false) {last}
    (start : RepeatedRecoveryCTL.Trace E (w,pinned,running) last)
    (step : S → Command → Bool × S) (s : S) :
    ∃ n ≤ 6, ∃ t, migration.run (record step) (s,[]) = ok (status n,t,program.take n) ∧
      ∀ k ≤ n, Protected w last (cut k) := by
  obtain ⟨n,hn,t,run⟩ := recorded step s
  refine ⟨n,hn,t,run,?_⟩
  intro k hk
  have tr := prefixTrace move start k (le_trans hk hn)
  exact ⟨MigrationCTL.arbitraryMigrations _ _ tr,
    MigrationCTL.diskRecovery w (crashTrace E tr)⟩

-- A concrete observer for all fault positions. Count only completed commands.
def interrupt (remaining : Nat) (_ : Command) := (decide (0 < remaining),remaining-1)

theorem witness (n : Nat) (hn : n ≤ 6) :
    migration.run (record interrupt) (n,[]) = ok (status n,0,program.take n) := by
  have : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [record,interrupt,migration.run,status,program]

-- The verification effect gates all subsequent commands. The callback
-- supplies only its own I/O success bit and updated private state.
def checked (step : S → Command → Bool × S) (equal : Bool) (s : S) (c : Command) :=
  let r := step s c
  match c with
  | Verify => (r.1 && equal,r.2)
  | _ => r

theorem rejected (step : S → Command → Bool × S) (s : S) :
    ∃ t cs, migration.run (record (checked step false)) (s,[]) = ok (.Aborted,t,cs) ∧
      (cs = [] ∨ cs = [Copy]) := by
  obtain ⟨b,t,h⟩ : ∃ b t, step s Copy = (b,t) := ⟨_,_,rfl⟩
  cases b
  · exact ⟨t,[],by simp [migration.run,record,checked,h],.inl rfl⟩
  · exact ⟨(step t Verify).2,[Copy],by simp [migration.run,record,checked,h],.inr rfl⟩

def plain (step : S → Command → Bool × S) : migration.Effects S where
  perform s c := ok (step s c)

/-- Erasing the observation log leaves the same driver result and state. -/
theorem erase (step : S → Command → Bool × S) (s : S) :
    (do let (o,t,_) ← migration.run (record step) (s,[])
        ok (o,t)) = migration.run (plain step) s := by
  simp only [migration.run,record,plain,bind_ok,uncurry]
  split_ifs <;> simp [uncurry]

theorem lastCommand (k : Nat) (hk : k ≤ 6) :
    (((program.take k).getLast?).map phase).getD pinned = cut k := by
  have : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

-- Disk contract for the six effects. During copying the private name can
-- contain arbitrary bytes. Before directory sync the atomic selector can
-- still name either image. Only successful cleanup removes the old name.
def effect (dst : MigrationCTL.Media) (kept : Bool) (junk : Option MigrationCTL.Media)
    (d : MigrationCTL.DiskState) : Command → MigrationCTL.DiskState
  | Copy => { d with right := junk }
  | Verify => { d with right := some dst }
  | Sync => d
  | Publish => if kept then { d with selector := .target } else d
  | Confirm => { d with selector := .target }
  | Cleanup => { d with left := none }

def initial (src : MigrationCTL.Store) (revision : Nat) : MigrationCTL.DiskState :=
  ⟨.source,revision,some src.media,none⟩

def execute (w : Window) (cs : List Command) (kept : Bool) (junk : Option MigrationCTL.Media) :=
  cs.foldl (effect w.dst.media kept junk) (initial w.src w.revision)

/-- Prefix refinement at the disk level, including the selector revision.
    Sync abstracts private durability, not publication. -/
theorem diskRefinement (w : Window) (move : w.update = false) (k : Nat) (hk : k ≤ 6)
    (kept : Bool) (junk : Option MigrationCTL.Media) :
    execute w (program.take k) kept junk = MigrationCTL.disk w (cut k) kept junk := by
  have : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases kept <;>
    simp [execute,program,effect,initial,MigrationCTL.disk,cut,MigrationCTL.version,move]

theorem rejectedDisk (src : MigrationCTL.Store) (revision : Nat)
    (dst : MigrationCTL.Media) (kept : Bool) (junk : Option MigrationCTL.Media)
    (cs : List Command) (h : cs = [] ∨ cs = [Copy]) :
    MigrationCTL.reopenDisk (cs.foldl (effect dst kept junk) (initial src revision)) =
      some ⟨revision,src.state⟩ := by
  rcases h with rfl|rfl <;> simp [effect,initial,MigrationCTL.reopenDisk,src.read]

def Rep (a : MigrationCTL.Store) (i : Word) (xs : Rows) := a.state = state i xs

/-- Link both extracted functions. The two row streams represent the
    source and decoded private image. Equality is derived, not assumed.
    The same result holds when this move follows another recovered window. -/
theorem transfer (src dst : MigrationCTL.Store) (revision : Nat)
    (different : MigrationCTL.backend src.media ≠ MigrationCTL.backend dst.media)
    (i j : Word) (xs ys : Rows) (a : Rep src i xs) (b : Rep dst j ys)
    (step : S → Command → Bool × S) (s : S) :
    ∃ equal, migration.matches scan i j xs ys = ok equal ∧
      let io := checked step equal
      if equal then
        ∃ w : Window, w.src = src ∧ w.dst = dst ∧ w.revision = revision ∧ w.update = false ∧
          ∃ n ≤ 6, ∃ t, migration.run (plain io) s = ok (status n,t) ∧
            migration.run (record io) (s,[]) = ok (status n,t,program.take n) ∧
            ∀ last, RepeatedRecoveryCTL.Trace E (w,pinned,running) last →
              ∀ k ≤ n, Protected w last ((((program.take k).getLast?).map phase).getD pinned) ∧
                ∀ kept junk, execute w (program.take k) kept junk = MigrationCTL.disk w (cut k) kept junk
      else
        src.state ≠ dst.state ∧ ∃ t cs, migration.run (plain io) s = ok (.Aborted,t) ∧
          migration.run (record io) (s,[]) = ok (.Aborted,t,cs) ∧ (cs = [] ∨ cs = [Copy]) ∧
          ∀ kept junk, MigrationCTL.reopenDisk
            (cs.foldl (effect dst.media kept junk) (initial src revision)) = some ⟨revision,src.state⟩ := by
  refine ⟨_,verify i j xs ys,?_⟩
  dsimp only
  by_cases eq : state i xs = state j ys
  · rw [decide_eq_true eq,ite_eq_left rfl]
    have identical : src.state = dst.state := a.trans (eq.trans b.symm)
    let w := MigrationCTL.migrate src dst revision different identical
    obtain ⟨n,hn,t,run⟩ := recorded (checked step true) s
    refine ⟨w,rfl,rfl,rfl,rfl,n,hn,t,?_,run,?_⟩
    · rw [← erase,run]; simp
    · intro last start k hk
      have bound := le_trans hk hn
      refine ⟨?_,diskRefinement w rfl k bound⟩
      rw [lastCommand k bound]
      have tr := prefixTrace (w := w) rfl start k bound
      exact ⟨MigrationCTL.arbitraryMigrations _ _ tr,
        MigrationCTL.diskRecovery w (crashTrace E tr)⟩
  · rw [decide_eq_false eq,ite_eq_right (by decide)]
    obtain ⟨t,cs,run,early⟩ := rejected step s
    refine ⟨fun h => eq (a.symm.trans (h.trans b)),t,cs,?_,run,early,fun kept junk => rejectedDisk _ _ _ kept junk _ early⟩
    rw [← erase,run]; simp

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.TypedGraph.MigrationBridge
