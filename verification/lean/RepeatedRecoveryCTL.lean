import RecoveryCTL

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.TypedGraph.RepeatedRecoveryCTL
open PersistCollections PersistCollections.BPlusTree.Cow RecoveryCTL RecoveryCTL.Mode
open scoped Classical
noncomputable section

variable {W P V A : Type}

/-- Ghost version with a whole payload. An equal sequence number alone is insufficient. -/
structure Version (A : Type) where
  number : Nat
  value : A

def Above (a b : Version A) := b.number ≤ a.number ∧ (b.number = a.number → a.value = b.value)

theorem same (a : Version A) : Above a a := ⟨le_rfl,fun _ => rfl⟩

theorem chain {a b c : Version A} (ab : Above a b) (bc : Above b c) : Above a c := by
  obtain ⟨h,e⟩ := ab
  obtain ⟨k,d⟩ := bc
  exact ⟨le_trans k h,fun eq => (e (by omega)).trans (d (by omega))⟩

structure Engine (W P V A : Type) where
  protocol : W → Protocol P V
  start : P
  bound : W → P → Version A
  result : W → V → Version A
  resume : W → Node P V → W → Prop
  confirmed : P → Prop
  sound : ∀ w, Sound (protocol w)
  entry : ∀ w, start ∈ (protocol w).phases
  advance : ∀ w p q, (protocol w).advance p = some q → Above (bound w q) (bound w p)
  read : ∀ w p v, v ∈ (protocol w).outcomes p → Above (result w v) (bound w p)
  handoff : ∀ w n u, n ∈ nodes (protocol w) → resume w n u → Above (bound u start) (bound w n.1)

variable (e : Engine W P V A)
abbrev Point (W P V : Type) := W × Node P V
def inside (x : Point W P V) := x.2 ∈ nodes (e.protocol x.1)
def lower (x : Point W P V) := e.bound x.1 x.2.1

/-- Local edges include re-crash. A new operation can begin only via resume. -/
inductive Step : Point W P V → Point W P V → Prop where
  | localEdge {w n m} : Modal.edge (graph (e.protocol w)) n m → Step (w,n) (w,m)
  | update {w n u} : inside e (w,n) → e.resume w n u → Step (w,n) (u,e.start,running)

theorem preserves {x y} (h : Step e x y) : inside e y ∧ Above (lower e y) (lower e x) := by
  cases h with
  | @localEdge w n m edge =>
    refine ⟨((graph (e.protocol w)).valid _ _ edge).2,?_⟩
    change Above (e.bound w m.1) (e.bound w n.1)
    have t : transition (e.protocol w) n m := (Finset.mem_filter.mp edge).2.2
    rcases t with rfl | ⟨_,_,a⟩ | ⟨_,eq,_⟩
    · exact same _
    · exact e.advance w _ _ a
    · rw [eq]; exact same _
  | update hn r =>
    exact ⟨(member _ _ _).mpr ⟨e.entry _,trivial⟩,e.handoff _ _ _ hn r⟩

-- The unbounded graph need not fit in a Finset. AG quantifies over all
-- finite reachable prefixes, EX over actual successors in this graph.
inductive Reach (x : Point W P V) : Point W P V → Prop where
  | refl : Reach x x
  | more {y z} : Reach x y → Step e y z → Reach x z

theorem inductionBound {x y} (hx : inside e x) (r : Reach e x y) :
    inside e y ∧ Above (lower e y) (lower e x) := by
  induction r with
  | refl => exact ⟨hx,same _⟩
  | more _ h ih => exact ⟨(preserves e h).1,chain (preserves e h).2 ih.2⟩

def AG (x : Point W P V) (f : Point W P V → Prop) := ∀ y, Reach e x y → f y
def EX (x : Point W P V) (f : Point W P V → Prop) := ∃ y, Step e x y ∧ f y

def guarantee (floor : Version A) (y : Point W P V) :=
  (y.2.2 = crashed → EX e y (fun z => ∃ v, z.2.2 = recovered v)) ∧
  (∀ v, y.2.2 = recovered v →
    (e.protocol y.1).good y.2.1 v ∧ Above (e.result y.1 v) floor) ∧
  y.2 ∈ CTL.spec (graph (e.protocol y.1)) (property (e.protocol y.1))

theorem global {x} (hx : inside e x) {floor} (h : Above (lower e x) floor) :
    AG e x (guarantee e floor) := by
  rintro ⟨w,p,s⟩ r
  obtain ⟨hy,b⟩ := inductionBound e hx r
  have hm := (member (e.protocol w) p s).mp hy
  refine ⟨?_,?_,verified _ (e.sound w) _ hy⟩
  · change s = crashed → _
    intro eq
    subst s
    obtain ⟨v,hv⟩ := (e.sound w).available p
    exact ⟨(w,p,recovered v),.localEdge ((coverage _ p hm.1 v).mpr hv),v,rfl⟩
  · intro v eq
    change s = recovered v at eq
    subst s
    exact ⟨(e.sound w).safe p v hm.2,chain (e.read w p v hm.2) (chain b h)⟩

/-- Track the actual last acknowledgement separately from the local lower
    bound. In particular an uncertain survivor is not an acknowledgement. -/
def ack (last : Version A) (y : Point W P V) :=
  if y.2.2 = running ∧ e.confirmed y.2.1 then lower e y else last

inductive Trace : Point W P V → Version A → Prop where
  | begin (w : W) : Trace (w,e.start,running) (e.bound w e.start)
  | more {x last y} : Trace x last → Step e x y → Trace y (ack e last y)

theorem invariant {x last} (t : Trace e x last) :
    inside e x ∧ Above (lower e x) last := by
  induction t with
  | begin w => exact ⟨(member _ _ _).mpr ⟨e.entry w,trivial⟩,same _⟩
  | more _ h ih =>
    refine ⟨(preserves e h).1,?_⟩
    unfold ack
    split
    · exact same _
    · exact chain (preserves e h).2 ih.2

theorem ackMono {x last y} (t : Trace e x last) (s : Step e x y) :
    Above (ack e last y) last := by
  unfold ack
  split
  · exact chain (preserves e s).2 (invariant e t).2
  · exact same _

def Repeated := ∀ x last, Trace e x last → AG e x (guarantee e last)

theorem repeated : Repeated e :=
  fun _ _ t => global e (invariant e t).1 (invariant e t).2

theorem newer (n : Nat) (a b : State) : Above ⟨n+1,b⟩ ⟨n,a⟩ :=
  ⟨Nat.le_succ n,by simp⟩

namespace Snapshot
open Snap Phase
structure Window where
  input : Snap.Input
  seq : Nat

def old (w : Window) : Version State := ⟨w.seq,w.input.old⟩
def fresh (w : Window) : Version State := ⟨w.seq+1,w.input.fresh⟩
def floor (w : Window) (p : Phase) := if p = confirmed then fresh w else old w
def view (w : Window) : Persistence.Cut → Version State
  | .directorySynced | .renamed true => fresh w
  | _ => old w

theorem payload (w : Window) (v : Persistence.Cut) :
    (view w v).value = Persistence.survivor w.input.old w.input.fresh v := by
  cases v with
  | renamed b => cases b <;> rfl
  | _ => rfl

theorem readFloor (w : Window) (p : Phase) (v : Persistence.Cut)
    (h : v ∈ Snap.cuts p) : Above (view w v) (floor w p) := by
  cases p <;> simp [Snap.cuts] at h <;> rcases h with rfl|rfl <;>
    simp only [view,floor,ite_true,reduceCtorEq,ite_false] <;> first | exact same _ | exact newer _ _ _

inductive Resume (w : Window) : Node Phase Persistence.Cut → Window → Prop where
  | commit {u} : old u = fresh w → Resume w (confirmed,running) u
  | restart {u p v} : old u = view w v → Resume w (p,recovered v) u

def engine : Engine Window Phase Persistence.Cut State where
  protocol w := Snap.protocol w.input
  start := writing
  bound := floor
  result := view
  resume := Resume
  confirmed p := p = confirmed
  sound w := Snap.sound w.input
  entry w := by simp [protocol]
  advance w p q h := by
    change Snap.advance p = some q at h
    cases p <;> simp [Snap.advance] at h <;> subst q <;>
      simp [floor] <;> first | exact same _ | exact newer _ _ _
  read := readFloor
  handoff w n u hn r := by
    have hu : floor u writing = old u := by simp [floor]
    rw [hu]
    cases r with
    | commit eq => rw [eq]; simp [floor]; exact same _
    | restart eq => rw [eq]; exact readFloor _ _ _ ((member _ _ _).mp hn).2
end Snapshot

namespace Log
open Wal Phase Disk

def seq (w : Wal.Input) := w.seq + w.ops.length
def old (w : Wal.Input) : Version State := ⟨seq w,w.old⟩
def fresh (w : Wal.Input) : Version State := ⟨seq w+1,w.fresh⟩
def floor (w : Wal.Input) : Phase → Version State
  | writing | pending => old w
  | _ => fresh w
def view (w : Wal.Input) : Wal.Disk → Version State
  | prior | torn => old w
  | _ => fresh w

theorem payload (w : Wal.Input) (d : Wal.Disk) : (view w d).value = Wal.version w d := by
  cases d <;> rfl

theorem readFloor (w : Wal.Input) (p : Phase) (d : Wal.Disk)
    (h : d ∈ Wal.cuts p) : Above (view w d) (floor w p) := by
  cases p <;> cases d <;> simp [Wal.cuts] at h <;> first | exact same _ | exact newer _ _ _

-- After sync we may append directly or finish checkpoint publication.
-- Matching uses the logical replayed prefix, including the sequence number.
inductive Resume (w : Wal.Input) : Node Phase Wal.Disk → Wal.Input → Prop where
  | commit {u p} : p ∈ [synced,checkpoint,trimmed] → old u = fresh w → Resume w (p,running) u
  | restart {u p d} : old u = view w d → Resume w (p,recovered d) u

def engine : Engine Wal.Input Phase Wal.Disk State where
  protocol := Wal.protocol
  start := writing
  bound := floor
  result := view
  resume := Resume
  confirmed p := p = synced
  sound := Wal.sound
  entry w := by simp [Wal.protocol]
  advance w p q h := by
    change Wal.advance p = some q at h
    cases p <;> simp [Wal.advance] at h <;> subst q <;> first | exact same _ | exact newer _ _ _
  read := readFloor
  handoff w n u hn r := by
    change Above (old u) _
    cases r with
    | commit h eq =>
      rw [eq]
      simp at h
      rcases h with rfl|rfl|rfl <;> exact same _
    | restart eq => rw [eq]; exact readFloor _ _ _ ((member _ _ _).mp hn).2
end Log

namespace Tree
open CowCTL (Window Phase hist diskImage)
open CowCTL.Phase
abbrev Contents := Nat × String × Nat × Option BPlusTree.Page
def view (v : Generation) : Version Contents := ⟨v.number,v.view.contents⟩
def floor (w : Window) (p : Phase) := view (hist w p).confirmed

-- Keep the exact candidate history, backing image, and decoder across a
-- restart. afterPower changes the visible root only, including process
-- restart when the chosen generation is already visible.
def continues (w : Window) (p : Phase) (s : History) (u : Window) :=
  u.base = s ∧ u.image = diskImage w p ∧ u.depth = w.depth ∧
    u.name = w.name ∧ u.codec = w.codec

inductive Resume (w : Window) : Node Phase Generation → Window → Prop where
  | commit {u} : continues w confirmed (hist w confirmed) u → Resume w (confirmed,running) u
  | restart {u p v} : continues w p ((hist w p).afterPower v) u → Resume w (p,recovered v) u

def engine : Engine Window Phase Generation Contents where
  protocol := cow
  start := ready
  bound := floor
  result _ := view
  resume := Resume
  confirmed p := p = confirmed
  sound := cowSound
  entry w := by simp [cow,CowCTL.phases]
  advance w p q h := by
    change CowCTL.advance p = some q at h
    cases p <;> simp [CowCTL.advance] at h <;> subst q <;> try exact same _
    have valid := ((w.prior.invariant.1.preserves (empty_invariant _ _)).1).1
    have lt := (valid.2 w.base.confirmed List.mem_cons_self).2.1
    change Above (view ⟨w.base.nextGeneration,w.view⟩) (view w.base.confirmed)
    exact ⟨lt.le,fun h => False.elim (lt.ne h)⟩
  read w p v hv := (CowCTL.safe w p v hv).1
  handoff w n u _ r := by
    change Above (view u.base.confirmed) _
    cases r with
    | commit h => rw [h.1]; exact same _
    | restart h => rw [h.1]; exact same _
end Tree

theorem allStrategies :
    Repeated Snapshot.engine ∧ Repeated Log.engine ∧ Repeated Tree.engine :=
  ⟨repeated _,repeated _,repeated _⟩

/-- Recovery itself never advances the acknowledgement, including recovery
    at a cut immediately following confirmation. -/
theorem restartTrace {w p last} (t : Trace e (w,p,crashed) last) (v : V)
    (hv : v ∈ (e.protocol w).outcomes p) : Trace e (w,p,recovered v) last := by
  have hp := ((member _ _ _).mp (invariant e t).1).1
  have edge := (coverage (e.protocol w) p hp v).mpr hv
  have next := Trace.more t (.localEdge edge)
  simpa [ack] using next

theorem crashTrace {w p s last} (t : Trace e (w,p,s) last) :
    Trace e (w,p,crashed) last := by
  have edge := crashAt (e.protocol w) p s (invariant e t).1
  simpa [ack] using Trace.more t (.localEdge edge)

theorem restartSafe {w p last} (t : Trace e (w,p,crashed) last) :
    (∃ v, Trace e (w,p,recovered v) last) ∧
    ∀ v ∈ (e.protocol w).outcomes p,
      (e.protocol w).good p v ∧ Above (e.result w v) last := by
  obtain ⟨v,hv⟩ := (e.sound w).available p
  exact ⟨⟨v,restartTrace e t v hv⟩,fun a ha =>
    ⟨(e.sound w).safe p a ha,chain (e.read w p a ha) (invariant e t).2⟩⟩

-- Construct the next input from the selected survivor and a legal new
-- operation. No validity proof for the next base is supplied by the caller.
namespace Snapshot
theorem continueAfter {w : Window} {p v last}
    (t : Trace engine (w,p,recovered v) last)
    {op : PersistCollections.Change} {out : State}
    (ok : PersistCollections.apply (view w v).value op = some out) (written : Nat) :
    ∃ u, u.input.op = op ∧ u.input.fresh = out ∧
      Trace engine (u,Snap.Phase.writing,running) last := by
  have h : Persistence.Snapshot (view w v).value := by
    rw [payload]
    exact .save w.input.trace w.input.step v
  let u : Window := ⟨⟨_,out,op,h,ok,w.input.codec,written⟩,(view w v).number⟩
  have r : Resume w (p,recovered v) u := .restart rfl
  have step : Step engine (w,p,recovered v) (u,.writing,running) :=
    .update (invariant engine t).1 r
  refine ⟨u,rfl,rfl,?_⟩
  simpa [ack,engine] using Trace.more t step
end Snapshot

namespace Log
/-- A normalized checkpoint of the replayed state represents the next
    logical base. Resume also permits a matching untrimmed log. -/
theorem continueAfter {w : Wal.Input} {p d last}
    (t : Trace engine (w,p,recovered d) last)
    {op : PersistCollections.Change} {out : State}
    (ok : PersistCollections.apply (view w d).value op = some out) :
    ∃ u : Wal.Input, u.op = op ∧ u.fresh = out ∧
      Trace engine (u,Wal.Phase.writing,running) last := by
  have h := ((member _ _ _).mp (invariant engine t).1).2
  have valid : (view w d).value.Valid := by
    rw [payload]
    exact ((Wal.sound w).safe p d h).2.1
  let u : Wal.Input := ⟨_,(view w d).number,[],_,op,out,valid,rfl,ok⟩
  have r : Resume w (p,recovered d) u := .restart rfl
  have step : Step engine (w,p,recovered d) (u,.writing,running) :=
    .update (invariant engine t).1 r
  refine ⟨u,rfl,rfl,?_⟩
  simpa [ack,engine] using Trace.more t step
end Log

namespace Tree
open CowCTL (Window hist diskImage)
open PersistCollections.BPlusTree.Cow.Physical
theorem continueAfter {w : Window} {p v last}
    (t : Trace engine (w,p,recovered v) last)
    {txn new file link orphan}
    (op : Operation w.depth w.name ((hist w p).afterPower v)
      (((hist w p).afterPower v).afterRename txn new))
    (bytes : WrittenTree w.codec ((diskImage w p).durable ++ orphan) new.tree file link) :
    ∃ u : Window, u.base = (hist w p).afterPower v ∧ u.view = new ∧
      Trace engine (u,CowCTL.Phase.ready,running) last := by
  let s := hist w p
  have hv : v ∈ s.candidates := ((member _ _ _).mp (invariant engine t).1).2
  have kept : Extends s.pages s.pages := by
    cases s.pages with
    | none => trivial
    | some f => exact ⟨[],by simp⟩
  have restart : Restart s .power ⟨some v.view.manifest,s.pages⟩ (s.afterPower v) :=
    .power v s.pages hv kept
  have prior := (CowCTL.maintained w p).restart restart
  let u : Window := ⟨_,_,_,_,_,txn,new,file,link,orphan,prior,op,bytes⟩
  have r : Resume w (p,recovered v) u := .restart ⟨rfl,rfl,rfl,rfl,rfl⟩
  have step : Step engine (w,p,recovered v) (u,.ready,running) :=
    .update (invariant engine t).1 r
  refine ⟨u,rfl,rfl,?_⟩
  simpa [ack,engine] using Trace.more t step
end Tree

/-- An ordinary cut advance is always enabled inside the phase list.
    In particular a durable barrier records its exact full version. -/
theorem confirmTrace {w p q last} (t : Trace e (w,p,running) last)
    (qmem : q ∈ (e.protocol w).phases) (a : (e.protocol w).advance p = some q)
    (barrier : e.confirmed q) : Trace e (w,q,running) (e.bound w q) := by
  have hp := ((member _ _ _).mp (invariant e t).1).1
  have edge := canAdvance _ _ _ hp qmem a
  simpa [ack,barrier,lower] using Trace.more t (.localEdge edge)

/-- No finite cutoff: every index of any infinite legal execution has
    the repeated CTL guarantee relative to its last acknowledgement. -/
theorem stream (w : W) (path : Nat → Point W P V)
    (start : path 0 = (w,e.start,running)) (steps : ∀ i, Step e (path i) (path (i+1))) :
    ∃ last : Nat → Version A, last 0 = e.bound w e.start ∧
      ∀ i, last (i+1) = ack e (last i) (path (i+1)) ∧ Above (last (i+1)) (last i) ∧
        AG e (path i) (guarantee e (last i)) := by
  let last : Nat → Version A := Nat.rec (motive := fun _ => Version A)
    (e.bound w e.start) (fun i prev => ack e prev (path (i+1)))
  have t : ∀ i, Trace e (path i) (last i) := by
    intro i
    induction i with
    | zero => rw [start]; exact .begin w
    | succ i ih => exact .more ih (steps i)
  exact ⟨last,rfl,fun i => ⟨rfl,ackMono e (t i) (steps i),repeated e _ _ (t i)⟩⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.TypedGraph.RepeatedRecoveryCTL
