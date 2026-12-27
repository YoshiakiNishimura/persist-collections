import ReplicaCost
import Folding

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaPipeline
open Aeneas Aeneas.Std Result ReplicaCost
open Planner.Folding (source)
open Planner (limit bound subS)
open Adaptive.TypedGraph.AdaptiveReplication
open scoped Classical
noncomputable section

theorem zero (n : K) : n = 0#u64 ↔ n.val = 0 :=
  ⟨by rintro rfl; rfl,by intro h; apply UScalar.eq_of_val_eq; exact h⟩

theorem divSpec (n d : K) (p : 0 < d.val) :
    core.num.U64.div_ceil n d = ok (cap (n.val ⌈/⌉ d.val)) := by
  simp only [core.num.U64.div_ceil,UScalar.div_ceil]
  split
  · omega
  congr 1
  apply UScalar.eq_of_val_eq
  have h : n.val ⌈/⌉ d.val ≤ limit := by
    rw [ceilDiv_le_iff_le_mul p]
    exact (bound n).trans (Nat.le_mul_of_pos_left _ p)
  simp only [cap,UScalar.ofNatCore_val_eq,min_eq_right h]

def sample (e : K) := if e.val = 0 then 1#u64 else e
def mean (old : Option K) (e : K) := match old with
  | none => sample e
  | some x => cap ((plus (times x 3#u64) (sample e)).val ⌈/⌉ 4)

theorem meanSpec (old : Option K) (e : K) :
    replica.smooth old e = ok (mean old e) ∧ 0 < (mean old e).val := by
  have pos : 0 < (sample e).val := by
    unfold sample
    split
    · decide
    · omega
  constructor
  · have h : (if e = 0#u64 then ok 1#u64 else ok e) = ok (sample e) := by
      simp only [sample,zero]; split <;> rfl
    simp only [replica.smooth,h,bind_ok]
    cases old with
    | none => rfl
    | some x =>
      simp only [mean,mulSpec,addSpec,lift,bind_ok]
      exact divSpec _ 4#u64 (by decide)
  · cases old with
    | none => exact pos
    | some x =>
      simp only [mean,plus,cap,UScalar.ofNatCore_val_eq]
      apply lt_min (by decide)
      by_contra! bad
      rw [ceilDiv_le_iff_le_mul (by decide : 0 < (4:Nat))] at bad
      unfold limit at *
      omega

def count (h d : K) := max 1 (min 32 (h.val ⌈/⌉ d.val))
theorem predictSpec (h d : K) (p : 0 < d.val) :
    ∃ k, replica.predict h d = ok k ∧ k.val = count h d ∧ 1 ≤ k.val ∧ k.val ≤ 32 := by
  simp only [replica.predict,divSpec h d p,bind_ok,zero]
  have le : h.val ⌈/⌉ d.val ≤ limit := by
    rw [ceilDiv_le_iff_le_mul p]
    exact (bound h).trans (Nat.le_mul_of_pos_left _ p)
  have ht : cap (h.val ⌈/⌉ d.val) > 32#u64 ↔ 32 < (cap (h.val ⌈/⌉ d.val)).val := Iff.rfl
  have cv : (cap (h.val ⌈/⌉ d.val)).val = h.val ⌈/⌉ d.val := min_eq_right le
  unfold count
  have n32 : (32#u64).val = 32 := rfl
  have n1 : (1#u64).val = 1 := rfl
  split
  · exact ⟨_,rfl,by omega⟩
  split
  next g => have := ht.mp g; exact ⟨_,rfl,by omega⟩
  next g => have := mt ht.mpr g; exact ⟨_,rfl,by omega⟩

theorem budgetSpec (b s r l : K) :
    ∃ k, replica.budget b s r l = ok k ∧ k.val = min (min limit (b.val*s.val) - r.val) l.val := by
  simp only [replica.budget,mulSpec,bind_ok]
  have h : (times b s).val = min limit (b.val*s.val) := by rfl
  split
  next le =>
    have : (times b s).val ≤ r.val := le
    exact ⟨_,rfl,by change 0 = _; omega⟩
  next gt =>
    have : r.val ≤ (times b s).val := le_of_not_ge gt
    obtain ⟨k,eq,v⟩ := subS _ _ this
    simp only [eq,bind_ok]
    split
    next lt =>
      have : k.val < l.val := lt
      exact ⟨_,rfl,by omega⟩
    next ge =>
      have : l.val ≤ k.val := le_of_not_gt ge
      exact ⟨_,rfl,by omega⟩

def bump (n : K) := plus n 1#u64
def leading : List Bool → K → K
  | true::xs,n => leading xs (bump n)
  | _,n => n

theorem commonSpec (xs : List Bool) (n : K) :
    replica.common_loop source xs n = ok (leading xs n) := by
  induction xs generalizing n with
  | nil => unfold replica.common_loop; rw [loop]; simp [replica.common_loop.body,source,leading]
  | cons b xs ih =>
    unfold replica.common_loop
    rw [loop]
    cases b with
    | false => simp [replica.common_loop.body,source,leading]
    | true =>
      have adv : replica.common_loop.body source (true::xs) n =
          ok (ControlFlow.cont (xs,bump n)) := by
        simp [replica.common_loop.body,source,addSpec,bump,lift]
      simp only [adv,bind_ok,leading]
      exact ih _

theorem leadingLength (xs : List Bool) (n : K) :
    (leading xs n).val = min limit (n.val + (xs.takeWhile id).length) := by
  induction xs generalizing n with
  | nil => simp [leading,min_eq_right (bound n)]
  | cons b xs ih =>
    cases b
    · simp [leading,min_eq_right (bound n)]
    · rw [leading,ih]
      have eq : (bump n).val = min limit (n.val+1) := rfl
      rw [eq]
      simp only [List.takeWhile,id,List.length_cons]
      omega

def changed (n : K) (same : Bool) := if same then n else bump n
theorem touchedSpec (xs : List Bool) :
    replica.touched source xs = ok (xs.foldl changed 0#u64) := by
  unfold replica.touched
  apply Planner.Folding.run
  intro n same
  cases same <;> simp [
    replica.Changed.Insts.Persist_collections_proof_kernelFoldingStepBoolU64.apply,changed,bump,addSpec]

theorem changedCount (xs : List Bool) (n : K) :
    (xs.foldl changed n).val = min limit (n.val + (xs.filter (!·)).length) := by
  induction xs generalizing n with
  | nil => simp [min_eq_right (bound n)]
  | cons b xs ih =>
    cases b
    · simp only [List.foldl_cons,changed,Bool.false_eq_true,ite_false,ih]
      have eq : (bump n).val = min limit (n.val+1) := rfl
      rw [eq]
      simp
      omega
    · simpa [changed] using ih n

abbrev State := Bill × K × K × Bool
abbrev ops := replica.Projection.Insts.Persist_collections_proof_kernelFoldingStepTupleTupleTupleU64U64U64U64U64U64Bool
def kind : Layout → replica.Layout
  | .whole => .Whole
  | .page => .Page
  | .log => .Log
  | .differential => .Differential

variable (s : Sample) (a x : Layout)
def project : replica.Projection :=
  ⟨kind x,decide (a ≠ x),s.size,s.width,s.touched,s.span,s.base,s.delta,s.missing,s.laterPatch⟩
def edit (first : Bool) := match x with
  | .whole => Edit.whole
  | .page => Edit.page (first && decide (a ≠ x)) (pages s.size) s.touched
  | .log => Edit.log s.span
  | .differential => Edit.patch (first && (decide (a ≠ x) || s.missing)) s.base
      (if first then s.delta else s.laterPatch)

def advance (state : State) (_ : Unit) : State :=
  let (b,d,r,f) := state
  let e := edit s a x f
  let p := parts s.size d r e
  (accrue b (price p (isWhole e) s.size s.width) f,p.parts,p.retained,false)

theorem stepLaw (state : State) (u : Unit) :
    ops.apply (project s a x) state u = ok (advance s a x state u) := by
  rcases state with ⟨b,d,r,f⟩
  have law := partsSpec s.size d r (edit s a x f)
  cases x <;> cases f <;>
    simp only [
      replica.Projection.Insts.Persist_collections_proof_kernelFoldingStepTupleTupleTupleU64U64U64U64U64U64Bool.apply,
      project,kind,advance,edit,rustParts,isWhole,uncurry,pagesSpec,Bool.true_and,Bool.false_and] at * <;>
    split_ifs <;> simp_all [chargeSpec,accrueSpec]

theorem repeatLaw (k : Nat) (b : Bill) (d r : K) :
    ((List.replicate k ()).foldl (advance s a x) (b,d,r,false)).1 =
    forecast s.size s.width (List.replicate k (edit s a x false)) d r b false := by
  induction k generalizing b d r with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ,List.foldl_cons,forecast,advance] at *
    apply ih

def ticks (k : Nat) := List.replicate k ()
theorem estimateSpec (space weight : K) :
    replica.estimate source (ticks (s.remaining+1)) (project s a x) s.depth s.retained =
      ok ((market s a space weight).bill x) := by
  have init : (if (project s a x).switch then ok 0#u64 else ok s.depth) = ok (startDepth s a x) := by
    by_cases h : a=x <;> simp [project,startDepth,h]
  simp only [replica.estimate,init,bind_ok,
    Planner.Folding.run ops (project s a x) (advance s a x) (stepLaw s a x)]
  simp only [ticks,List.replicate_succ,List.foldl_cons]
  generalize h : List.foldl _ _ _ = state
  rcases state with ⟨b,d,r,f⟩
  have eq := congrArg Prod.fst h
  dsimp only [advance] at eq
  rw [repeatLaw] at eq
  exact congrArg Result.ok eq.symm

abbrev selectOps := replica.Select.Insts.Persist_collections_proof_kernelFoldingStepTupleTBoolTupleU64U64U64U64PairOptionPairTU64Bool Layout
abbrev Entry := Layout × Bool × Bill
variable (m : Market)
def entry (x : Layout) : Entry := (x,decide (x=m.active),m.bill x)
def policy : replica.Select := ⟨m.budget,m.weight⟩

theorem pickSpec (best : Best) (valid : Bool) (y : Layout) :
    replica.Select.Insts.Persist_collections_proof_kernelFoldingStepTupleTBoolTupleU64U64U64U64PairOptionPairTU64Bool.apply (policy m) (best,valid) (entry m y) =
      ok (offer m best y,valid || decide (y=m.active ∧ fits m y)) := by
  have sc : replica.score (m.bill y).1 (m.bill y).2.1 (m.bill y).2.2.2 m.weight = ok (cost m y) :=
    scoreSpec _ _
  have off := offerSpec m best y
  unfold entry policy
  generalize eq : m.bill y = b at sc off ⊢
  rcases b with ⟨i,j,k,l⟩
  simp only [
    replica.Select.Insts.Persist_collections_proof_kernelFoldingStepTupleTBoolTupleU64U64U64U64PairOptionPairTU64Bool.apply,
    uncurry] at *
  rw [sc,bind_ok,off,bind_ok]
  have hf : k ≤ m.budget ↔ fits m y := by unfold fits; rw [eq]; rfl
  cases valid <;> by_cases h : y = m.active <;> simp [replica.fits,hf,h]

theorem selectLoop (xs : List Layout) (b : Best) (v : Bool) :
    folding.fold_loop source selectOps (xs.map (entry m)) (b,v) (policy m) =
    ok (xs.foldl (offer m) b,v || decide (m.active ∈ xs ∧ fits m m.active)) := by
  induction xs generalizing b v with
  | nil => unfold folding.fold_loop; rw [loop]; simp [folding.fold_loop.body,source]
  | cons y xs ih =>
    unfold folding.fold_loop
    rw [loop]
    have adv : folding.fold_loop.body source selectOps (policy m) ((y::xs).map (entry m)) (b,v) =
        ok (ControlFlow.cont (xs.map (entry m),(offer m b y,v || decide (y=m.active ∧ fits m y)))) := by
      simp only [uncurry,List.map_cons,bind_ok,folding.fold_loop.body,source,pickSpec]
    simp only [adv,bind_ok,List.foldl_cons]
    unfold folding.fold_loop at ih
    rw [ih]
    by_cases h : y = m.active
    · subst y; by_cases f : fits m m.active <;> simp [f]
    · simp [h,Ne.symm h]

theorem selectSpec :
    replica.select source (layouts.map (entry m)) (policy m) =
      ok (layouts.foldl (offer m) none,decide (fits m m.active)) := by
  have mem : m.active ∈ layouts := by cases m.active <;> simp [layouts]
  simp only [replica.select,folding.fold,selectLoop,mem,true_and,Bool.false_or]

/-- The adapter supplies finite comparisons in slice order. Suffix streams
    exclude the already matched prefix. Base streams are used only if present. -/
structure Raw where
  elapsed : K
  prior : Option K
  horizon : K
  blocks : K
  blockSize : K
  reserve : K
  ceiling : K
  width : K
  size : K
  depth : K
  history : K
  weight : K
  front : List Bool
  back : List Bool
  pagesSame : List Bool
  base : Option K
  baseFront : List Bool
  baseBack : List Bool
  previous : Option (K × K)

variable (r : Raw)
def assemble (n : Nat) (l u bl bu touched : K) : Sample :=
  let span := r.size.val-l.val-u.val
  let delta := if r.base.isSome then r.size.val-bl.val-bu.val else span
  let drift := match r.previous with
    | none => span
    | some (i,j) => min r.size.val (max j.val (l.val+span) - min i.val l.val)
  ⟨r.size,r.width,touched,r.depth,r.history,cap span,r.base.getD r.size,cap delta,
    r.base.isNone,cap (max delta drift),n-1⟩

def observed (n : Nat) := assemble r n (leading r.front 0#u64) (leading r.back 0#u64)
  (leading r.baseFront 0#u64) (leading r.baseBack 0#u64) (r.pagesSame.foldl changed 0#u64)

def observe (n : Nat) : Result Sample := do
  let l ← replica.common source r.front
  let u ← replica.common source r.back
  let bl ← replica.common source r.baseFront
  let bu ← replica.common source r.baseBack
  let t ← replica.touched source r.pagesSame
  ok (assemble r n l u bl bu t)

theorem observeSpec (n : Nat) : observe r n = ok (observed r n) := by
  simp only [observe,replica.common,commonSpec,touchedSpec,bind_ok,observed]

def evaluate (n : Nat) : List Layout → Result (List Entry)
  | [] => ok []
  | y::ys => do
    let bill ← replica.estimate source (ticks n) (project s a y) s.depth s.retained
    let tail ← evaluate n ys
    ok ((y,decide (y=a),bill)::tail)

theorem evaluateSpec (space weight : K) (ys : List Layout) :
    evaluate s a (s.remaining+1) ys = ok (ys.map (entry (market s a space weight))) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [evaluate,estimateSpec s a y space weight,bind_ok,ih,List.map_cons,entry,market]

def pipeline : Result (Best × Bool) := do
  let d ← replica.smooth r.prior r.elapsed
  let k ← replica.predict r.horizon d
  let space ← replica.budget r.blocks r.blockSize r.reserve r.ceiling
  let obs ← observe r k.val
  let entries ← evaluate obs a k.val layouts
  replica.select source entries ⟨space,r.weight⟩

def roundMarket (space : K) :=
  market (observed r (count r.horizon (mean r.prior r.elapsed))) a space r.weight

theorem pipelineSpec :
    ∃ space : K, space.val = min (min limit (r.blocks.val*r.blockSize.val)-r.reserve.val) r.ceiling.val ∧
      let t := roundMarket a r space
      pipeline a r = ok (layouts.foldl (offer t) none,decide (fits t a)) := by
  obtain ⟨d,pos⟩ := meanSpec r.prior r.elapsed
  obtain ⟨k,p,v,lo,hi⟩ := predictSpec r.horizon _ pos
  obtain ⟨space,b,eq⟩ := budgetSpec r.blocks r.blockSize r.reserve r.ceiling
  refine ⟨space,eq,?_⟩
  simp only [pipeline,d,p,b,bind_ok,observeSpec,v]
  let z := observed r (count r.horizon (mean r.prior r.elapsed))
  have len : z.remaining + 1 = count r.horizon (mean r.prior r.elapsed) := by
    change count _ _ - 1 + 1 = _
    omega
  have ev := evaluateSpec z a space r.weight layouts
  rw [len] at ev
  rw [ev,bind_ok]
  exact selectSpec _

open Adaptive.TypedGraph
open PersistCollections RepeatedRecoveryCTL RecoveryCTL.Mode
open MigrationCTL (engine)

/-- The callback outcome is external. An uncertain write need not leave the
    disk unchanged, even when the in-memory session does not advance. -/
def execute (pending : Option Layout) (success : Bool) : Result (Control × Bool) := do
  let (best,valid) ← pipeline a r
  let old : Control := ⟨a,pending⟩
  match best with
  | none => ok (old,false)
  | some (y,_) =>
    let wait ← replica.hold valid (decide (y ≠ a)) (decide (pending = some y))
    let trial : Control := if wait then ⟨a,some y⟩ else ⟨y,none⟩
    let saved ← replica.finish old trial success
    ok (saved,true)

theorem executeSpec (pending : Option Layout) (q : Forecast) (k : K)
    (h : pipeline a r = ok (some (q.winner,k),decide (q.staging a ≤ q.space))) (success : Bool) :
    let c : Control := ⟨a,pending⟩
    execute a r pending success = ok ((if success then choose c q else c),true) := by
  intro c
  have step := stepSpec c q
  simp only [decideStep,c] at step
  simp only [execute,h,bind_ok,uncurry]
  have hold := holdSpec c q
  simp only [c] at hold
  rw [hold,bind_ok] at step ⊢
  split at step <;> simp_all only [decide_eq_true_eq,replica.finish,Result.ok.injEq]
  all_goals split <;> simp_all [c]

open MigrationCTL (Side)
open ReplicationUnits (Data Packed)
open Replication (chosen visible bundle)

def Readable (c : Control) (q : Forecast) : Prop :=
  ∀ w p last, History c q (w,p,running) last →
    ∀ (kept : Bool) (n : Nat) (debris : List Nat), (∀ i ∈ debris, i ≤ n) →
    ∀ (attrs : Side → Data) (ctx : Side → AdaptiveReplication.Context)
      (g : Packed (layout (ctx (chosen p kept)) (survivor c q (chosen p kept)))
        (bundle w n attrs (chosen p kept))),
    let side := chosen p kept
    let head := if visible p kept then n+1 else n
    let v := MigrationCTL.version w side
    ReplicationUnits.readHead head debris g v.number = some (attrs side,v) ∧
    v.value.Valid ∧ Above v last ∧ StrategyWrites.Safe engine w p side last

theorem endToEnd (pending : Option Layout) :
    let c : Control := ⟨a,pending⟩
    ∃ space : K, space.val = min (min limit (r.blocks.val*r.blockSize.val)-r.reserve.val) r.ceiling.val ∧
      let t := roundMarket a r space
      ((∀ y, ¬fits t y) ∧ ∀ success, execute a r pending success = ok (c,false)) ∨
      (∃ q : Forecast, q.space = space.val ∧ (∀ y, q.staging y = (t.bill y).2.2.1.val) ∧
       (∀ y, fits t y → Wins t q.winner y) ∧ fits t q.winner ∧
       q.staging (choose c q).active ≤ q.space ∧
       (∀ success, execute a r pending success = ok ((if success then choose c q else c),true)) ∧
       (∀ ctx xs, (request q ctx xs).execute (choose c q).active = xs) ∧
       Readable c q ∧
       ∀ w p mode last, History c q (w,p,mode) last → ∀ kept : Bool,
        Above (MigrationCTL.version w (Replication.chosen p kept)) last ∧
        AG engine (w,p,recovered (Replication.chosen p kept)) (guarantee engine last)) := by
  intro c
  obtain ⟨space,eq,run⟩ := pipelineSpec a r
  refine ⟨space,eq,?_⟩
  let t := roundMarket a r space
  have opt := optimal t
  change pipeline a r = ok (layouts.foldl (offer t) none,decide (fits t a)) at run
  rcases win : layouts.foldl (offer t) none with _|⟨y,k⟩ <;> rw [win] at opt run
  · left
    exact ⟨opt,fun _ => by simp only [execute,run,bind_ok,uncurry]; rfl⟩
  · right
    let q := quotePlan t y opt.2.1
    refine ⟨q,rfl,fun _ => rfl,opt.2.2,opt.2.1,feasible c q,?_,contents c q,
      fun _ _ _ h => adaptiveRecovery h,
      fun _ _ _ _ hist kept => restartSafety hist kept⟩
    apply executeSpec a r pending q k
    rw [run]
    have e : decide (fits t a) = decide (q.staging a ≤ q.space) := by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      rfl
    rw [e]
    rfl

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaPipeline
