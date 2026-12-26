import RepeatedRecoveryCTL

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.TypedGraph.MigrationCTL
open PersistCollections PersistCollections.BPlusTree PersistCollections.BPlusTree.Cow
open PersistCollections.BPlusTree.Cow.Physical
open RecoveryCTL RecoveryCTL.Mode RepeatedRecoveryCTL
open scoped Classical
noncomputable section

/-- An immutable backend image, including the exact WAL replay boundary.
    Local counters are not compared across stores. -/
inductive Media where
  | snapshot (codec : Persistence.SnapshotCodec) (bytes : Bytes)
  | wal (base : State) (seq : Nat) (log : List IndexRecovery.Frame)
  | cow (codec : Codec) (file : Bytes) (root : Manifest) (depth : Nat)

def backend : Media → Persistence.Backend
  | .snapshot .. => .snapshot
  | .wal .. => .wal
  | .cow .. => .cow

def decode : Media → Option State
  | .snapshot f b => f.decode b
  | .wal s n log => (IndexRecovery.accepted n none log).bind (IndexRecovery.primary s)
  | .cow codec b m d => (load codec b m).map (fun v => Persistence.version v d)

structure Store where
  media : Media
  state : State
  valid : state.Valid
  read : decode media = some state

def snapshot (f : Persistence.SnapshotCodec) (s : State) (valid : s.Valid) : Store :=
  ⟨.snapshot f (f.encode s),s,valid,f.roundtrip s valid⟩

-- A fresh checkpoint has a private empty log, even if the old WAL survives.
def checkpoint (s : State) (valid : s.Valid) : Store :=
  ⟨.wal s 0 [],s,valid,rfl⟩

def replayed (a : Wal.Input) : Store := by
  have ok : IndexRecovery.primary a.base (a.ops ++ [a.op]) = some a.fresh := by
    simp [IndexRecovery.primary_append,a.prior,IndexRecovery.primary,a.step]
  refine ⟨.wal a.base a.seq (Wal.log a),a.fresh,IndexRecovery.primary_valid _ a.valid ok,?_⟩
  simp [decode,Wal.log,Wal.replay _ _ none (.inl rfl),ok]

def treeStore (codec : Codec) (file : Bytes) (m : Manifest) (v : View) (root : Root)
    (rep : Represents v root)
    (read : (load codec file m).map View.contents = some v.contents) : Store := by
  refine ⟨.cow codec file m root.depth,⟨root.rows,v.manifest.nextId⟩,rep.2.2,?_⟩
  simp only [decode]
  cases h : load codec file m with
  | none => simp [h] at read
  | some u =>
    simp only [h,Option.map_some,Option.some.injEq,View.contents,Prod.mk.injEq] at read
    rw [Option.map_some,← Persistence.represented rep]
    simp [Persistence.version,read.2.2.1,read.2.2.2]

def stagedTree (codec : Codec) (file : Bytes) (link : Option Link) (v : View) (root : Root)
    (rep : Represents v root) (written : WrittenTree codec [] v.tree file link) : Store :=
  treeStore codec file (physicalRoot v file link) v root rep
    (by simpa using (WrittenTree.spec (v := v) written).2 [])

def recoveredTree (w : CowCTL.Window) (p : CowCTL.Phase) (v : Generation)
    (hv : v ∈ (CowCTL.hist w p).candidates) : Store :=
  let h := CowCTL.safe w p v hv
  let i := CowCTL.diskImage w p
  treeStore w.codec i.durable (i.roots v.number) v.view h.2.1.choose h.2.1.choose_spec
    (by simpa using h.2.2 [])

/-- A logical update changes the revision. Migration changes only the
    selector, even when the destination's physical counters start over. -/
inductive Action (a b : Store) : Bool → Prop where
  | move : backend a.media ≠ backend b.media → a.state = b.state → Action a b false
  | write (op : PersistCollections.Change) : backend a.media = backend b.media →
      PersistCollections.apply a.state op = some b.state → Action a b true

structure Window where
  src : Store
  dst : Store
  revision : Nat
  update : Bool
  action : Action src dst update

inductive Phase where
  | pinned | copying | validated | synced | switching | activated | committed | cleanup
inductive Side where
  | source | target
open Phase Side

def advance (w : Window) : Phase → Option Phase
  | pinned => some copying
  | copying => some validated
  | validated => some synced
  | synced => some switching
  | switching => some (if w.update then committed else activated)
  | activated | committed => some cleanup
  | cleanup => none

-- Atomic selector replacement. Before the directory barrier both names
-- must remain live. An interrupted private copy is never selectable.
def choices : Phase → List Side
  | pinned | copying | validated | synced => [source]
  | switching => [source,target]
  | activated | committed | cleanup => [target]

variable (w : Window)
def store : Side → Store
  | source => w.src
  | target => w.dst

def version (s : Side) : Version State :=
  ⟨if s = target ∧ w.update then w.revision+1 else w.revision,(store w s).state⟩

theorem unchanged (h : w.update = false) : version w target = version w source := by
  have eq : w.src.state = w.dst.state := by
    have a := w.action
    rw [h] at a
    cases a with | move _ e => exact e
  simp [version,store,h,eq]

theorem ordered : Above (version w target) (version w source) := by
  cases h : w.update with
  | false => rw [unchanged w h]; exact same _
  | true => simp [version,h,store]; exact newer _ _ _

def floor : Phase → Version State
  | activated | committed | cleanup => version w target
  | _ => version w source

def protocol : Protocol Phase Side where
  phases := {pinned,copying,validated,synced,switching,activated,committed,cleanup}
  advance := advance w
  outcomes := choices
  good p s := decode (store w s).media = some (version w s).value ∧
    (version w s).value.Valid ∧ Above (version w s) (floor w p)

theorem sound : Sound (protocol w) := by
  constructor
  · intro p; cases p <;> simp [protocol,choices]
  · intro p s h
    refine ⟨(store w s).read,(store w s).valid,?_⟩
    cases p <;> cases s <;> simp [protocol,choices] at h <;> first | exact same _ | exact ordered w

/-- A new window pins the exact surviving image and its revision before
    permitting writes. Failure to pin remains a crash of the previous window. -/
def pins (s : Side) (u : Window) :=
  u.src = store w s ∧ u.revision = (version w s).number

inductive Resume : Node Phase Side → Window → Prop where
  | done {u} : pins w target u → Resume (cleanup,running) u
  | restart {p s u} : pins w s u → Resume (p,recovered s) u

theorem pinnedVersion {s u} (h : pins w s u) :
    version u source = version w s := by
  change Version.mk _ u.src.state = _
  simp [version,store,h.1,h.2]

theorem progress (p q : Phase) (a : advance w p = some q) :
    Above (floor w q) (floor w p) := by
  cases p <;> simp [advance] at a <;> subst q <;> try exact same _
  split <;> exact ordered w

def engine : Engine Window Phase Side State where
  protocol := protocol
  start := pinned
  bound := floor
  result := version
  resume := Resume
  confirmed p := p = committed
  sound := sound
  entry _ := by simp [protocol]
  advance := progress
  read w p s h := ((sound w).safe p s h).2.2
  handoff w n u hn r := by
    change Above (version u source) _
    cases r with
    | done h => rw [pinnedVersion w h]; exact same _
    | restart h =>
      rw [pinnedVersion w h]
      exact ((sound w).safe _ _ ((member _ _ _).mp hn).2).2.2

theorem arbitraryMigrations : Repeated engine := repeated engine

theorem atCrash {p last} (t : Trace engine (w,p,crashed) last) :
    (∃ s, Trace engine (w,p,recovered s) last) ∧
    ∀ s ∈ choices p, decode (store w s).media = some (version w s).value ∧
      (version w s).value.Valid ∧ Above (version w s) last := by
  obtain ⟨ex,safe⟩ := restartSafe engine t
  exact ⟨ex,fun s hs => ⟨(safe s hs).1.1,(safe s hs).1.2.1,(safe s hs).2⟩⟩

theorem bothSurvive {last} (t : Trace engine (w,switching,crashed) last)
    (h : w.update = false) :
    Trace engine (w,switching,recovered source) last ∧
    Trace engine (w,switching,recovered target) last ∧
    decode w.src.media = decode w.dst.media := by
  have eq := congrArg Version.value (unchanged w h)
  exact ⟨restartTrace engine t source (by simp [engine,protocol,choices]),
    restartTrace engine t target (by simp [engine,protocol,choices]),
    w.src.read.trans ((congrArg some eq.symm).trans w.dst.read.symm)⟩

-- Construct a move for every ordered pair of different strategies given
-- a staged copy of the same logical state. No target counter is reused.
def migrate (a b : Store) (n : Nat) (diff : backend a.media ≠ backend b.media)
    (eq : a.state = b.state) : Window := ⟨a,b,n,false,.move diff eq⟩

theorem retry {p s last} (t : Trace engine (w,p,recovered s) last)
    (b : Store) (diff : backend (store w s).media ≠ backend b.media)
    (eq : (store w s).state = b.state) :
    Trace engine (migrate (store w s) b (version w s).number diff eq,pinned,running) last := by
  let u := migrate (store w s) b (version w s).number diff eq
  have r : Resume w (p,recovered s) u := .restart ⟨rfl,rfl⟩
  have step : Step engine (w,p,recovered s) (u,pinned,running) :=
    .update (RepeatedRecoveryCTL.invariant engine t).1 r
  simpa [ack,engine,u] using Trace.more t step

/-- The selector is a durable name plus the logical revision. A torn
    private image can be absent, malformed, or even a stale valid store. -/
structure DiskState where
  selector : Side
  revision : Nat
  left : Option Media
  right : Option Media

def disk (p : Phase) (kept : Bool) (partialImage : Option Media) : DiskState :=
  let old := some w.src.media
  let new := some w.dst.media
  let rev := (version w target).number
  match p with
  | pinned => ⟨source,w.revision,old,none⟩
  | copying => ⟨source,w.revision,old,partialImage⟩
  | validated | synced => ⟨source,w.revision,old,new⟩
  | switching =>
    if kept then ⟨target,rev,old,new⟩ else ⟨source,w.revision,old,new⟩
  | activated | committed => ⟨target,rev,old,new⟩
  | cleanup => ⟨target,rev,none,new⟩

def reopenDisk (d : DiskState) : Option (Version State) :=
  let file := match d.selector with
    | source => d.left
    | target => d.right
  (file.bind decode).map (Version.mk d.revision)

theorem selectorCoverage (p : Phase) (s : Side) (junk : Option Media) :
    s ∈ choices p ↔ ∃ kept, (disk w p kept junk).selector = s := by
  cases p <;> cases s <;> simp [choices,disk,Bool.exists_bool]

theorem diskRead (p : Phase) (kept : Bool) (junk : Option Media) :
    reopenDisk (disk w p kept junk) = some (version w (disk w p kept junk).selector) := by
  cases p <;> cases kept <;>
    simp [disk,reopenDisk,version,store,w.src.read,w.dst.read]

theorem diskRecovery {p last} (t : Trace engine (w,p,crashed) last)
    (kept : Bool) (junk : Option Media) :
    let d := disk w p kept junk
    ∃ v, reopenDisk d = some v ∧ v.value.Valid ∧ Above v last ∧
      Trace engine (w,p,recovered d.selector) last := by
  intro d
  have h := (selectorCoverage w p d.selector junk).mpr ⟨kept,rfl⟩
  have ok := (atCrash w t).2 d.selector h
  exact ⟨_,diskRead w p kept junk,ok.2.1,ok.2.2,restartTrace engine t _ h⟩

/-- A successful move can traverse every phase without acknowledging
    a previously uncertain application update. -/
theorem finishMove {last} (t : Trace engine (w,pinned,running) last)
    (move : w.update = false) : Trace engine (w,cleanup,running) last := by
  have next : ∀ p q, advance w p = some q → q ≠ committed →
      Trace engine (w,p,running) last → Trace engine (w,q,running) last := by
    intro p q h ne tr
    have mem : ∀ r, r ∈ (protocol w).phases := by intro r; cases r <;> simp [protocol]
    have edge := canAdvance (protocol w) p q (mem p) (mem q) h
    simpa [ack,engine,ne] using Trace.more tr (.localEdge edge)
  apply next activated _ rfl (by simp)
  apply next switching _ (by simp [advance,move]) (by simp)
  apply next synced _ rfl (by simp)
  apply next validated _ rfl (by simp)
  apply next copying _ rfl (by simp)
  exact next pinned _ rfl (by simp) t

theorem continueFromCleanup {last} (t : Trace engine (w,cleanup,running) last)
    (u : Window) (pin : pins w target u) :
    Trace engine (u,pinned,running) last := by
  have step : Step engine (w,cleanup,running) (u,pinned,running) :=
    .update (RepeatedRecoveryCTL.invariant engine t).1 (Resume.done pin)
  simpa [ack,engine] using Trace.more t step

/-- Validate the decoded rows and allocation cursor, independent of
    physical layout, checkpoint sequence, and B+ tree page addresses. -/
def checkedMove (a b : Store) (n : Nat) (diff : backend a.media ≠ backend b.media)
    (ok : Persistence.SameVersion a.state b.state) : Window :=
  migrate a b n diff (Persistence.version_ext a.valid b.valid ok)

theorem rejectMixed (h : w.update = false) :
    Persistence.SameVersion w.src.state w.dst.state := by
  have eq : w.dst.state = w.src.state := congrArg Version.value (unchanged w h)
  rw [eq]
  exact ⟨rfl,fun _ => Iff.rfl⟩

/-- Non-vacuity for arbitrarily long routes, including returns to a
    previously used backend. Each installation has a private image. -/
theorem routes (f : Nat → Store) (n : Nat)
    (diff : ∀ i, backend (f i).media ≠ backend (f (i+1)).media)
    (ok : ∀ i, Persistence.SameVersion (f i).state (f (i+1)).state) :
    ∀ i, Trace engine (checkedMove (f i) (f (i+1)) n (diff i) (ok i),cleanup,running)
      ⟨n,(f 0).state⟩ := by
  intro i
  induction i with
  | zero =>
    apply finishMove _ _ rfl
    have t := RepeatedRecoveryCTL.Trace.begin (e := engine) (checkedMove (f 0) (f 1) n (diff 0) (ok 0))
    simpa [engine,floor,version,store,checkedMove,migrate] using t
  | succ i ih =>
    apply finishMove _ _ rfl
    exact continueFromCleanup _ ih _ ⟨rfl,by simp [version,checkedMove,migrate]⟩

/-- From one representable tree, obtain images of all three kinds.
    Every strategy sequence with adjacent changes is realizable for this
    payload. In particular the sequence may revisit either old strategy. -/
theorem anyRoute (f : Persistence.SnapshotCodec) (tree : Store)
    (kind : backend tree.media = .cow) (n : Nat) (route : Nat → Persistence.Backend)
    (diff : ∀ i, route i ≠ route (i+1)) :
    ∀ i, ∃ u, backend u.src.media = route i ∧ backend u.dst.media = route (i+1) ∧
      Trace engine (u,cleanup,running) ⟨n,tree.state⟩ := by
  let image : Persistence.Backend → Store
    | .snapshot => snapshot f tree.state tree.valid
    | .wal => checkpoint tree.state tree.valid
    | .cow => tree
  have tag : ∀ b, backend (image b).media = b := by
    intro b; cases b <;> first | rfl | exact kind
  have payload : ∀ b, (image b).state = tree.state := by intro b; cases b <;> rfl
  have neq : ∀ i, backend (image (route i)).media ≠ backend (image (route (i+1))).media :=
    fun i => by rw [tag,tag]; exact diff i
  have ok : ∀ i, Persistence.SameVersion (image (route i)).state (image (route (i+1))).state :=
    fun i => by rw [payload,payload]; exact ⟨rfl,fun _ => Iff.rfl⟩
  intro i
  have t := routes (fun j => image (route j)) n neq ok i
  rw [payload] at t
  exact ⟨_,tag _,tag _,t⟩

theorem infinite (path : Nat → Point Window Phase Side)
    (start : path 0 = (w,pinned,running)) (steps : ∀ i, Step engine (path i) (path (i+1))) :
    ∃ last : Nat → Version State, last 0 = version w source ∧
      ∀ i, last (i+1) = ack engine (last i) (path (i+1)) ∧ Above (last (i+1)) (last i) ∧
        AG engine (path i) (guarantee engine (last i)) :=
  stream engine w path start steps

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.TypedGraph.MigrationCTL
