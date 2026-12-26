import ReplicationUnits
import Adaptive

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.TypedGraph.AdaptiveReplication
open PersistCollections
open RepeatedRecoveryCTL RecoveryCTL.Mode
open MigrationCTL (Window Phase Side engine)
open ReplicationUnits (Data Strategy Packed)
open Replication (chosen visible bundle)
open scoped Classical
noncomputable section

/-- Controller identity excludes the changing base and log contents. -/
inductive Layout where
  | whole | page | log | differential

structure Context where
  base : Data
  history : List Data

def layout (ctx : Context) : Layout → Strategy
  | .whole => .whole
  | .page => .page
  | .log => .log ctx.base ctx.history
  | .differential => .differential ctx.base

/-- Forecasts can be stale. Only eligibility of a proposed winner matters
    for the controller. An infeasible round does not publish an image. -/
structure Forecast where
  space : Nat
  staging : Layout → Nat
  winner : Layout
  fits : staging winner ≤ space

def request (q : Forecast) (ctx : Context) (xs : Data) :
    Adaptive.Request Layout Data where
  valid l := q.staging l ≤ q.space
  best := q.winner
  eligible := q.fits
  execute l := ReplicationUnits.rebuild (layout ctx l) (ReplicationUnits.plan (layout ctx l) xs)
  reference := xs
  correct _ _ := ReplicationUnits.roundtrip _ _

abbrev Control := Adaptive.Control Layout

def choose (c : Control) (q : Forecast) :=
  Adaptive.step c (request q ⟨[],[]⟩ [])

theorem feasible (c : Control) (q : Forecast) :
    q.staging (choose c q).active ≤ q.space :=
  Adaptive.safe c (request q ⟨[],[]⟩ [])

theorem sameChoice (c : Control) (q : Forecast) (ctx : Context) (xs : Data) :
    Adaptive.step c (request q ctx xs) = choose c q := by
  simp [Adaptive.step,choose,request]
  split_ifs <;> rfl

theorem contents (c : Control) (q : Forecast) (ctx : Context) (xs : Data) :
    (request q ctx xs).execute (choose c q).active = xs := by
  rw [← sameChoice c q ctx xs]
  exact (request q ctx xs).correct _ (Adaptive.safe _ _)

/-- The old layout stays selectable until publication. A restart keeps
    the surviving layout but discards the session's pending observation. -/
def survivor (c : Control) (q : Forecast) : Side → Layout
  | .source => c.active
  | .target => (choose c q).active

def resume (c : Control) (q : Forecast) : RecoveryCTL.Mode Side → Control
  | .recovered s => ⟨survivor c q s,none⟩
  | _ => choose c q

abbrev Position := RepeatedRecoveryCTL.Point Window Phase Side

/-- A controller request is fixed for one publication window. Local
    protocol edges include crash, recovery and another crash. -/
inductive History : Control → Forecast → Position → Version State → Prop where
  | begin (c q w) : History c q (w,engine.start,running) (engine.bound w engine.start)
  | localStep {c q w n m last}
      (prior : History c q (w,n) last)
      (edge : Modal.edge (RecoveryCTL.graph (engine.protocol w)) n m) :
      History c q (w,m) (ack engine last (w,m))
  | next {c q w n last u}
      (prior : History c q (w,n) last) (legal : engine.resume w n u) (fresh : Forecast) :
      History (resume c q n.2) fresh (u,engine.start,running)
        (ack engine last (u,engine.start,running))
  | rejected {c q x last} (prior : History c q x last) : History c q x last

theorem erase {c q x last} (h : History c q x last) : Trace engine x last := by
  induction h with
  | begin => exact .begin _
  | localStep _ edge ih => exact .more ih (.localEdge edge)
  | next _ legal _ ih =>
    exact .more ih (.update (RepeatedRecoveryCTL.invariant engine ih).1 legal)
  | rejected _ ih => exact ih

theorem always {c q x last} (h : History c q x last) :
    AG engine x (guarantee engine last) :=
  MigrationCTL.arbitraryMigrations _ _ (erase h)

theorem adaptiveRecovery {c q w p last}
    (h : History c q (w,p,running) last)
    (kept : Bool) (n : Nat) (debris : List Nat) (old : ∀ m ∈ debris, m ≤ n)
    (attrs : Side → Data) (ctx : Side → Context)
    (g : Packed (layout (ctx (chosen p kept)) (survivor c q (chosen p kept)))
      (bundle w n attrs (chosen p kept))) :
    let side := chosen p kept
    let head := if visible p kept then n+1 else n
    let v := MigrationCTL.version w side
    ReplicationUnits.readHead head debris g v.number = some (attrs side,v) ∧
    v.value.Valid ∧ Above v last ∧
    StrategyWrites.Safe engine w p side last :=
  ReplicationUnits.recovery (erase h) kept n debris old attrs _ g

/-- A witnessed recovery is itself an adaptive history. The same lemma
    can be applied again after a new forecast, update or repeated crash. -/
theorem restart {c q w p mode last}
    (h : History c q (w,p,mode) last) (kept : Bool) :
    History c q (w,p,recovered (chosen p kept)) last := by
  have inside := (RepeatedRecoveryCTL.invariant engine (erase h)).1
  have crash : History c q (w,p,crashed) last := by
    simpa [ack] using History.localStep h (RecoveryCTL.crashAt _ p mode inside)
  have hp := ((RecoveryCTL.member _ _ _).mp inside).1
  have edge := (RecoveryCTL.coverage (engine.protocol w) p hp (chosen p kept)).mpr
    (Replication.allowed p kept)
  simpa [ack] using History.localStep crash edge

theorem restartSafety {c q w p mode last}
    (h : History c q (w,p,mode) last) (kept : Bool) :
    let side := chosen p kept
    Above (MigrationCTL.version w side) last ∧
    AG engine (w,p,recovered side) (guarantee engine last) := by
  intro side
  have ag := always (restart h kept)
  exact ⟨((ag _ .refl).2.1 side rfl).2,ag⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.TypedGraph.AdaptiveReplication
