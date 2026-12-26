import CowCTL
import Persistence

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.TypedGraph.RecoveryCTL
open PersistCollections PersistCollections.BPlusTree.Cow
open scoped Classical
noncomputable section

/-- A cut describes a durable prefix and every allowed observation from it.
    Safety and availability are obligations, not filters on graph edges. -/
structure Protocol (P V : Type) where
  phases : Finset P
  advance : P → Option P
  outcomes : P → List V
  good : P → V → Prop

structure Sound {P V : Type} (w : Protocol P V) : Prop where
  available : ∀ p, ∃ v, v ∈ w.outcomes p
  safe : ∀ p v, v ∈ w.outcomes p → w.good p v

inductive Mode (V : Type) where
  | running | crashed | recovered (v : V)
open Mode
abbrev Node (P V : Type) := P × Mode V
variable {P V : Type} (w : Protocol P V)

def nodes : Finset (Node P V) := w.phases.biUnion fun p =>
  {(p,running),(p,crashed)} ∪ (w.outcomes p).toFinset.image (fun v => (p,recovered v))

theorem member (p : P) (s : Mode V) :
    (p,s) ∈ nodes w ↔ p ∈ w.phases ∧ match s with
    | recovered v => v ∈ w.outcomes p
    | _ => True := by
  cases s <;> simp [nodes]

def transition (x y : Node P V) : Prop :=
  y = (x.1,crashed) ∨
  (x.2 = running ∧ y.2 = running ∧ w.advance x.1 = some y.1) ∨
  (x.2 = crashed ∧ y.1 = x.1 ∧ ∃ v, y.2 = recovered v)

def graph : Modal.Model (Node P V) where
  states := nodes w
  pred y := (nodes w).filter fun x => y ∈ nodes w ∧ transition w x y
  valid := by
    intro y x h
    exact ⟨(Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2.1⟩

theorem coverage (p : P) (hp : p ∈ w.phases) (v : V) :
    Modal.edge (graph w) (p,crashed) (p,recovered v) ↔ v ∈ w.outcomes p := by
  constructor
  · intro e
    exact ((member w _ _).mp ((graph w).valid _ _ e).2).2
  · intro hv
    exact Finset.mem_filter.mpr ⟨(member w _ _).mpr ⟨hp,trivial⟩,
      (member w _ _).mpr ⟨hp,hv⟩,.inr (.inr ⟨rfl,rfl,v,rfl⟩)⟩

def crashedLabel := (nodes w).filter fun x => x.2 = crashed
def recoveredLabel := (nodes w).filter fun x => ∃ v, x.2 = recovered v
def goodLabel := (nodes w).filter fun x => ∃ v, x.2 = recovered v ∧ w.good x.1 v

def localCheck : CTL.Formula (Node P V) :=
  .binary .con
    (.binary .dis (.unary .neg (.atom (crashedLabel w)))
      (.unary .ex (.atom (recoveredLabel w))))
    (.binary .dis (.unary .neg (.atom (recoveredLabel w))) (.atom (goodLabel w)))

def property : CTL.Formula (Node P V) := .unary .always (localCheck w)

theorem localOK (ok : Sound w) (x : Node P V) (hx : x ∈ nodes w) :
    x ∈ CTL.eval (graph w) (localCheck w) := by
  rcases x with ⟨p,s⟩
  have hp := ((member w p s).mp hx).1
  simp only [localCheck,CTL.eval,CTL.run2,CTL.run1,Finset.mem_inter,
    Finset.mem_union,Finset.mem_sdiff,Modal.existsSem]
  constructor
  · by_cases e : s = crashed
    · subst s
      obtain ⟨v,hv⟩ := ok.available p
      have hy := (member w p (recovered v)).mpr ⟨hp,hv⟩
      exact .inr ⟨(p,recovered v),⟨hy,Finset.mem_filter.mpr ⟨hy,v,rfl⟩⟩,(coverage w p hp v).mpr hv⟩
    · exact .inl ⟨hx,fun h => e (Finset.mem_filter.mp h.2).2⟩
  · by_cases h : (p,s) ∈ recoveredLabel w
    · obtain ⟨v,e⟩ := (Finset.mem_filter.mp h).2
      change s = recovered v at e
      subst s
      exact .inr ⟨hx,Finset.mem_filter.mpr
        ⟨hx,v,rfl,ok.safe p v ((member w p (recovered v)).mp hx).2⟩⟩
    · exact .inl ⟨hx,fun a => h a.2⟩

def Verified := ∀ x ∈ nodes w, x ∈ CTL.spec (graph w) (property w)

theorem verified (ok : Sound w) : Verified w := by
  intro x hx
  rw [← CTL.correct]
  change x ∈ Modal.ag (graph w) (CTL.eval (graph w) (localCheck w))
  apply (Nu.largestSafe (graph w).states
    (· ∈ CTL.eval (graph w) (localCheck w)) (graph w).pred).2 (nodes w)
    (Finset.Subset.refl _) _ hx
  exact fun y hy => ⟨localOK w ok y hy,fun _ hz _ => hz⟩

def cow (c : CowCTL.Window) : Protocol CowCTL.Phase Generation :=
  ⟨CowCTL.phases,CowCTL.advance,fun p => (CowCTL.hist c p).candidates,CowCTL.complete c⟩

theorem cowSound (c : CowCTL.Window) : Sound (cow c) :=
  ⟨fun p => ⟨(CowCTL.hist c p).confirmed,List.mem_cons_self⟩,CowCTL.safe c⟩

-- A concrete Restart cannot disappear when moving to the shared graph.
theorem cowCoverage (c : CowCTL.Window) (p : CowCTL.Phase) {kind disk next}
    (r : Restart (CowCTL.hist c p) kind disk next) :
    Modal.edge (graph (cow c)) (p,crashed) (p,recovered next.visible) := by
  have hp : p ∈ (cow c).phases := by cases p <;> simp [cow,CowCTL.phases]
  apply (coverage (cow c) p hp next.visible).mpr
  have e := (CowCTL.covers c p r).1
  exact (CowCTL.member c p (.recovered next.visible)).mp ((CowCTL.graph c).valid _ _ e).2

theorem crashAt (p : P) (s : Mode V) (h : (p,s) ∈ nodes w) :
    Modal.edge (graph w) (p,s) (p,crashed) :=
  Finset.mem_filter.mpr ⟨h,(member w _ _).mpr ⟨((member w _ _).mp h).1,trivial⟩,.inl rfl⟩

theorem canAdvance (p q : P) (hp : p ∈ w.phases) (hq : q ∈ w.phases)
    (h : w.advance p = some q) :
    Modal.edge (graph w) (p,running) (q,running) :=
  Finset.mem_filter.mpr ⟨(member w _ _).mpr ⟨hp,trivial⟩,(member w _ _).mpr ⟨hq,trivial⟩,
    .inr (.inl ⟨rfl,rfl,h⟩)⟩

namespace Snap
open Persistence
structure Input where
  old : State
  fresh : State
  op : PersistCollections.Change
  trace : Snapshot old
  step : PersistCollections.apply old op = some fresh
  codec : SnapshotCodec
  written : Nat

inductive Phase where
  | writing | synced | rename | confirmed
open Phase
def cuts : Phase → List Persistence.Cut
  | writing => [.writing]
  | synced => [.fileSynced]
  | rename => [.renamed false,.renamed true]
  | confirmed => [.directorySynced]

def advance : Phase → Option Phase
  | writing => some synced
  | synced => some rename
  | rename => some confirmed
  | confirmed => none

def protocol (a : Input) : Protocol Phase Persistence.Cut where
  phases := {writing,synced,rename,confirmed}
  advance := advance
  outcomes := cuts
  good p c :=
    let v := survivor a.old a.fresh c
    a.codec.decode (files a.codec a.old a.fresh a.written c).1 = some v ∧
    v.Valid ∧ (v = a.old ∨ v = a.fresh) ∧ (p = confirmed → v = a.fresh)

theorem sound (a : Input) : Sound (protocol a) := by
  constructor
  · intro p; cases p <;> simp [protocol,cuts]
  · intro p c h
    obtain ⟨read,whole,_⟩ := snapshot_read a.trace a.step a.codec a.written c (.textEq "")
    refine ⟨read,snapshot_valid (.save a.trace a.step c),whole,?_⟩
    intro e
    subst p
    have eq : c = .directorySynced := by simpa [protocol,cuts] using h
    rw [eq]; rfl
end Snap

namespace Wal
open IndexRecovery

def frames (seq : Nat) : List Op → List IndexRecovery.Frame
  | [] => []
  | op::ops => .complete (seq+1) op :: frames (seq+1) ops

theorem replay (seq : Nat) (ops : List Op) (prev : Option Nat)
    (h : prev = none ∨ prev = some seq) :
    accepted seq prev (frames seq ops) = some ops := by
  induction ops generalizing seq prev with
  | nil => rfl
  | cons op ops ih =>
    rcases h with rfl|rfl <;> simp [frames,accepted,ih (seq+1) (some (seq+1)) (.inr rfl)]

theorem stale (seq limit : Nat) (ops : List Op) (prev : Option Nat)
    (h : prev = none ∨ prev = some seq) (bound : seq + ops.length ≤ limit) :
    accepted limit prev (frames seq ops) = some [] := by
  induction ops generalizing seq prev with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.length_cons] at bound
    have le : seq+1 ≤ limit := by omega
    rcases h with rfl|rfl <;> simp [frames,accepted,le,ih (seq+1) (some (seq+1)) (.inr rfl) (by omega)]

structure Input where
  base : State
  seq : Nat
  ops : List Op
  old : State
  op : Op
  fresh : State
  valid : base.Valid
  prior : primary base ops = some old
  step : PersistCollections.apply old op = some fresh

inductive Phase where
  | writing | pending | synced | checkpoint | trimmed
inductive Disk where
  | prior | torn | full | retained | emptyLog
open Phase Disk

def cuts : Phase → List Disk
  | writing => [prior,torn]
  | pending => [prior,torn,full]
  | synced => [full]
  | checkpoint => [full,retained]
  | trimmed => [emptyLog]

def advance : Phase → Option Phase
  | writing => some pending
  | pending => some synced
  | synced => some checkpoint
  | checkpoint => some trimmed
  | trimmed => none

variable (a : Input)
def log := frames a.seq (a.ops ++ [a.op])
def high := a.seq + (a.ops ++ [a.op]).length

def read (policy : Policy) (img : Option IndexMaintenance.Postings) :
    Disk → Option (State × IndexMaintenance.Cache)
  | prior => recover a.base a.seq (frames a.seq a.ops) policy img
  | torn => recover a.base a.seq (frames a.seq a.ops ++ [.torn]) policy img
  | full => recover a.base a.seq (log a) policy img
  | retained => recover a.fresh (high a) (log a) policy img
  | emptyLog => recover a.fresh (high a) [] policy img

def version : Disk → State
  | prior | torn => a.old
  | _ => a.fresh

theorem decoded (d : Disk) (pol : Policy) (img : Option IndexMaintenance.Postings) :
    read a pol img d = some (canonical (version a d)) := by
  have all : primary a.base (a.ops ++ [a.op]) = some a.fresh := by
    simp [primary_append,a.prior,primary,a.step]
  have skipped := stale a.seq (high a) (a.ops ++ [a.op]) none (.inl rfl) le_rfl
  cases d <;> simp only [read,version,crash_recovery,torn_tail,log,skipped,
    replay _ _ none (.inl rfl),Option.bind_some,all,a.prior] <;> rfl

def protocol : Protocol Phase Disk where
  phases := {writing,pending,synced,checkpoint,trimmed}
  advance := advance
  outcomes := cuts
  good p d :=
    let v := version a d
    (∀ pol img, read a pol img d = some (canonical v)) ∧ v.Valid ∧
    (v = a.old ∨ v = a.fresh) ∧ (p ≠ writing → p ≠ pending → v = a.fresh)

theorem sound : Sound (protocol a) := by
  constructor
  · intro p; cases p <;> simp [protocol,cuts]
  · intro p d h
    have old := primary_valid _ a.valid a.prior
    have fresh := apply_preserves_valid _ _ _ old a.step
    refine ⟨decoded a d,?_⟩
    cases p <;> cases d <;> simp_all [protocol,cuts,version]
end Wal

theorem allStrategies :
    (∀ s, Verified (Snap.protocol s)) ∧ (∀ a, Verified (Wal.protocol a)) ∧
    (∀ c, Verified (cow c)) :=
  ⟨fun s => verified _ (Snap.sound s),fun a => verified _ (Wal.sound a),
    fun c => verified _ (cowSound c)⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.TypedGraph.RecoveryCTL
