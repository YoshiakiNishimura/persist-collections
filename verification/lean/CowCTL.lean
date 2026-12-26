import CTL
import ByteMaintenance

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.TypedGraph.CowCTL
open PersistCollections PersistCollections.BPlusTree PersistCollections.BPlusTree.Cow
open PersistCollections.BPlusTree.Cow.Physical
open scoped Classical
noncomputable section

-- One publication window after any maintained history. The first five cuts
-- have the same durable roots. Arbitrary unfinished append bytes are tails.
inductive Phase where
  | ready | allocated | writing | written | synced | renamed | confirmed
open Phase

def phases : Finset Phase := {ready,allocated,writing,written,synced,renamed,confirmed}

def advance : Phase → Option Phase
  | ready => some allocated
  | allocated => some writing
  | writing => some written
  | written => some synced
  | synced => some renamed
  | renamed => some confirmed
  | confirmed => none

structure Window where
  depth : Nat
  name : String
  codec : Codec
  base : History
  image : Image
  txn : Transaction
  view : View
  file : Bytes
  link : Option Link
  orphan : Bytes
  prior : Maintained depth name codec base image
  action : Operation depth name base (base.afterRename txn view)
  bytes : WrittenTree codec (image.durable ++ orphan) view.tree file link

variable (w : Window)

def hist : Phase → History
  | renamed => w.base.afterRename w.txn w.view
  | confirmed => (w.base.afterRename w.txn w.view).afterConfirm
  | _ => w.base

def diskImage : Phase → Image
  | renamed | confirmed => publish w.base w.image w.view w.file w.link
  | _ => w.image

theorem maintained (p : Phase) :
    Maintained w.depth w.name w.codec (hist w p) (diskImage w p) := by
  have renamedRun := w.prior.rename w.action w.bytes
  cases p <;> first | exact w.prior | exact renamedRun | exact renamedRun.confirm

inductive Mode where
  | running | crashed | recovered (v : Generation)
open Mode
abbrev Node := Phase × Mode

def nodes : Finset Node := phases.biUnion fun p =>
  {(p,running),(p,crashed)} ∪ (hist w p).candidates.toFinset.image (fun v => (p,recovered v))

theorem member (p : Phase) (s : Mode) :
    (p,s) ∈ nodes w ↔ match s with
    | recovered v => v ∈ (hist w p).candidates
    | _ => True := by
  have hp : p ∈ phases := by cases p <;> simp [phases]
  cases s <;> simp [nodes,hp]

def transition (x y : Node) : Prop :=
  y = (x.1,crashed) ∨
  (x.2 = running ∧ y.2 = running ∧ advance x.1 = some y.1) ∨
  (x.2 = crashed ∧ y.1 = x.1 ∧ ∃ v, y.2 = recovered v)

def graph : Modal.Model Node where
  states := nodes w
  pred y := (nodes w).filter fun x => y ∈ nodes w ∧ transition x y
  valid := by
    intro y x h
    exact ⟨(Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2.1⟩

theorem edgeOf {x y : Node} (hx : x ∈ nodes w) (hy : y ∈ nodes w) (e : transition x y) :
    Modal.edge (graph w) x y := Finset.mem_filter.mpr ⟨hx,hy,e⟩

def complete (p : Phase) (v : Generation) : Prop :=
  Recent v (hist w p).confirmed ∧ (∃ r, Represents v.view r) ∧
  ∀ tail : Bytes, (load w.codec ((diskImage w p).durable ++ tail)
    ((diskImage w p).roots v.number)).map View.contents = some v.view.contents

theorem safe (p : Phase) (v : Generation) (hv : v ∈ (hist w p).candidates) :
    complete w p v := by
  let s := hist w p
  have kept : Extends s.pages s.pages := by
    cases s.pages with
    | none => trivial
    | some f => exact ⟨[],by simp⟩
  have restart : Restart s .power ⟨some v.view.manifest,s.pages⟩ (s.afterPower v) :=
    .power v s.pages hv kept
  have run := maintained w p
  obtain ⟨_,floor,_,repr⟩ := recover_after_run run.invariant.1 restart
  exact ⟨floor,repr,fun tail => (recover_maintained run restart tail).2.2⟩

theorem canCrash (p : Phase) (s : Mode) (h : (p,s) ∈ nodes w) :
    Modal.edge (graph w) (p,s) (p,crashed) :=
  edgeOf w h ((member w p crashed).mpr trivial) (.inl rfl)

theorem canAdvance (p q : Phase) (h : advance p = some q) :
    Modal.edge (graph w) (p,running) (q,running) :=
  edgeOf w ((member w p running).mpr trivial) ((member w q running).mpr trivial)
    (.inr (.inl ⟨rfl,rfl,h⟩))

theorem recoveryEdge (p : Phase) (v : Generation) (hv : v ∈ (hist w p).candidates) :
    Modal.edge (graph w) (p,crashed) (p,recovered v) :=
  edgeOf w ((member w p crashed).mpr trivial) ((member w p (recovered v)).mpr hv)
    (.inr (.inr ⟨rfl,rfl,v,rfl⟩))

-- Every allowed process or power restart has an edge, including a survivor
-- from an earlier pending rename. No successful restart is silently dropped.
theorem covers (p : Phase) {kind disk next} (r : Restart (hist w p) kind disk next) :
    Modal.edge (graph w) (p,crashed) (p,recovered next.visible) ∧
    reopen w.depth w.name disk = some next.visible.view ∧ complete w p next.visible := by
  have run := (maintained w p).invariant.1
  have hv : next.visible ∈ (hist w p).candidates := by
    cases r with
    | process => exact (run.preserves (empty_invariant _ _)).1.1.1
    | power v file possible => exact possible
  exact ⟨recoveryEdge w p _ hv,(recover_after_run run r).2.2.1,safe w p _ hv⟩

def crashedLabel := (nodes w).filter fun x => x.2 = crashed
def recoveredLabel := (nodes w).filter fun x => ∃ v, x.2 = recovered v
def goodLabel := (nodes w).filter fun x => ∃ v, x.2 = recovered v ∧ complete w x.1 v

def localCheck : CTL.Formula Node :=
  .binary .con
    (.binary .dis (.unary .neg (.atom (crashedLabel w)))
      (.unary .ex (.atom (recoveredLabel w))))
    (.binary .dis (.unary .neg (.atom (recoveredLabel w))) (.atom (goodLabel w)))

def property : CTL.Formula Node := .unary .always (localCheck w)

theorem localOK (x : Node) (hx : x ∈ nodes w) :
    x ∈ CTL.eval (graph w) (localCheck w) := by
  rcases x with ⟨p,s⟩
  simp only [localCheck,CTL.eval,CTL.run2,CTL.run1,Finset.mem_inter,
    Finset.mem_union,Finset.mem_sdiff,Modal.existsSem]
  constructor
  · by_cases e : s = crashed
    · subst s
      let v := (hist w p).confirmed
      have hv : v ∈ (hist w p).candidates := List.mem_cons_self
      have hy := (member w p (recovered v)).mpr hv
      exact .inr ⟨(p,recovered v),⟨hy,Finset.mem_filter.mpr ⟨hy,v,rfl⟩⟩,recoveryEdge w p v hv⟩
    · exact .inl ⟨hx,fun h => e (Finset.mem_filter.mp h.2).2⟩
  · by_cases h : (p,s) ∈ recoveredLabel w
    · obtain ⟨v,e⟩ := (Finset.mem_filter.mp h).2
      change s = recovered v at e
      subst s
      exact .inr ⟨hx,Finset.mem_filter.mpr
        ⟨hx,v,rfl,safe w p v ((member w p (recovered v)).mp hx)⟩⟩
    · exact .inl ⟨hx,fun a => h a.2⟩

theorem verified (x : Node) (hx : x ∈ nodes w) :
    x ∈ CTL.eval (graph w) (property w) := by
  change x ∈ Modal.ag (graph w) (CTL.eval (graph w) (localCheck w))
  apply (Nu.largestSafe (graph w).states
    (· ∈ CTL.eval (graph w) (localCheck w)) (graph w).pred).2 (nodes w)
    (Finset.Subset.refl _) _ hx
  exact fun y hy => ⟨localOK w y hy,fun _ hz _ => hz⟩

theorem initialCheck : (ready,running) ∈ CTL.spec (graph w) (property w) := by
  rw [← CTL.correct]
  exact verified w _ ((member w ready running).mpr trivial)

/-- At the writing cut even a partially persisted frame in a reserved hole
    reloads the same contents as the recovered node. -/
theorem reuseCut (v : Generation) (hv : v ∈ w.base.candidates)
    (start cut : Nat) (page : DiskPage)
    (fits : start + (frame w.codec page).length ≤ w.image.durable.length)
    (free : Free w.codec w.base w.image
      (fun i => start ≤ i ∧ i < start + (frame w.codec page).length)) (tail : Bytes) :
    Modal.edge (graph w) (writing,crashed) (writing,recovered v) ∧
    Recent v w.base.confirmed ∧
    (load w.codec (splice w.image.durable start ((frame w.codec page).take cut) ++ tail)
      (w.image.roots v.number)).map View.contents = some v.view.contents := by
  have kept : Extends w.base.pages w.base.pages := by
    cases w.base.pages with
    | none => trivial
    | some f => exact ⟨[],by simp⟩
  have r : Restart w.base .power ⟨some v.view.manifest,w.base.pages⟩ (w.base.afterPower v) :=
    .power v w.base.pages hv kept
  exact ⟨recoveryEdge w writing v hv,recover_splice w.prior start cut page fits free r tail⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.TypedGraph.CowCTL
