import CostProof
import AdaptiveReplication

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaCost
open Aeneas Aeneas.Std Result
open Planner (limit sat bound product narrow)
abbrev K := Std.U64
def cap (n : Nat) : K := UScalar.ofNatCore (min limit n)
  (Nat.lt_succ_of_le (min_le_left _ _))
def plus (a b : K) := cap (a.val+b.val)
def times (a b : K) := cap (a.val*b.val)
local infixl:65 " ⊕ₛ " => plus
local infixl:70 " ⊗ₛ " => times

theorem addSpec (a b : K) : core.num.U64.saturating_add a b = plus a b := by
  apply UScalar.eq_of_val_eq
  rw [sat]
  simp only [plus,cap,UScalar.ofNatCore_val_eq]

theorem mulSpec (a b : K) : replica.scale a b = ok (times a b) := by
  obtain ⟨z,m,v⟩ := product a b
  simp only [replica.scale,lift,bind_ok,m]
  split
  next h =>
    have l : limit < z.val := h
    congr 1
    apply UScalar.eq_of_val_eq
    simp only [times,cap,UScalar.ofNatCore_val_eq,← v,min_eq_left l.le]
    rfl
  next h =>
    have l : z.val ≤ limit := Nat.le_of_not_lt h
    congr 1
    apply UScalar.eq_of_val_eq
    simp only [narrow z l,times,cap,UScalar.ofNatCore_val_eq,← v,min_eq_right l]

def pages (x : K) := cap (x.val ⌈/⌉ 4096)
theorem pagesSpec (x : K) : core.num.U64.div_ceil x 4096#u64 = ok (pages x) := by
  simp only [core.num.U64.div_ceil,UScalar.div_ceil]
  split
  · contradiction
  congr 1
  apply UScalar.eq_of_val_eq
  have h : x.val ⌈/⌉ 4096 ≤ limit := by
    rw [ceilDiv_le_iff_le_mul (by decide : 0 < (4096 : Nat))]
    exact le_trans (bound x) (by decide)
  simp only [pages,cap,UScalar.ofNatCore_val_eq,min_eq_right h]

abbrev Bill := K × K × K × K
def price (p : replica.Parts) (whole : Bool) (n w : K) : Bill :=
  let envelope := if whole then 32#u64 else 128#u64 ⊕ₛ p.parts ⊗ₛ 128#u64
  let bytes := p.payload ⊕ₛ p.created ⊗ₛ 16#u64 ⊕ₛ envelope
  let links := p.parts ⊗ₛ 256#u64
  let blocks := pages bytes ⊕ₛ p.created
  (w ⊗ₛ (bytes ⊕ₛ links), w ⊗ₛ (p.created ⊕ₛ 1#u64),
   4096#u64 ⊕ₛ w ⊗ₛ (blocks ⊗ₛ 4096#u64 ⊕ₛ links),
   w ⊗ₛ (p.retained ⊕ₛ envelope ⊕ₛ p.parts ⊗ₛ 1024#u64) ⊕ₛ n ⊗ₛ p.replay)

theorem chargeSpec (p : replica.Parts) (whole : Bool) (n w : K) :
    replica.charge p whole n w = ok (price p whole n w) := by
  cases whole <;> simp [replica.charge,price,mulSpec,addSpec,pagesSpec,lift]

def objective (b : Bill) (weight : K) :=
  b.1 ⊕ₛ b.2.1 ⊗ₛ 4096#u64 ⊕ₛ b.2.2.2 ⊗ₛ weight

theorem scoreSpec (b : Bill) (weight : K) :
    replica.score b.1 b.2.1 b.2.2.2 weight = ok (objective b weight) := by
  simp only [replica.score,mulSpec,addSpec,lift,bind_ok,objective]

inductive Edit where
  | whole
  | page (fresh : Bool) (total touched : K)
  | log (span : K)
  | patch (reset : Bool) (base delta : K)

def parts (n depth retained : K) : Edit → replica.Parts
  | .whole => ⟨n,0#u64,0#u64,n,0#u64⟩
  | .page fresh total touched =>
    ⟨if fresh then n else touched ⊗ₛ 4096#u64,if fresh then total else touched,total,n,0#u64⟩
  | .log span =>
    if depth.val = 0 ∨ 32 < depth.val then ⟨n,1#u64,1#u64,n,0#u64⟩
    else ⟨span,1#u64,depth ⊕ₛ 1#u64,retained ⊕ₛ span,depth⟩
  | .patch reset base delta =>
    if reset then ⟨n,1#u64,1#u64,n,0#u64⟩
    else ⟨delta,1#u64,2#u64,base ⊕ₛ delta,1#u64⟩

def rustParts (n d r : K) : Edit → Result replica.Parts
  | .whole => replica.whole n
  | .page f t k => replica.page f n t k
  | .log s => replica.log n d r s
  | .patch f b k => replica.patch n f b k

theorem partsSpec (n d r : K) (e : Edit) : rustParts n d r e = ok (parts n d r e) := by
  cases e with
  | whole => rfl
  | page f t k => cases f <;> simp [rustParts,parts,replica.page,mulSpec]
  | patch f b k => cases f <;> simp [rustParts,parts,replica.patch,replica.base,lift,addSpec]
  | log s =>
    simp only [rustParts,parts,replica.log,replica.base,lift,bind_ok,addSpec]
    have hz : d = 0#u64 ↔ d.val = 0 := ⟨by rintro rfl; rfl,by intro h; apply UScalar.eq_of_val_eq; exact h⟩
    have ht : d > 32#u64 ↔ 32 < d.val := Iff.rfl
    simp only [hz,ht]
    split_ifs <;> first | rfl | tauto

def accrue (a b : Bill) (first : Bool) : Bill :=
  (a.1 ⊕ₛ b.1,a.2.1 ⊕ₛ b.2.1,if first then b.2.2.1 else a.2.2.1,b.2.2.2)

theorem accrueSpec (a b : Bill) (f : Bool) : replica.accrue a b f = ok (accrue a b f) := by
  rcases a with ⟨_,_,_,_⟩; rcases b with ⟨_,_,_,_⟩
  cases f <;> simp [replica.accrue,accrue,lift,addSpec]

def isWhole : Edit → Bool | .whole => true | _ => false

def forecast (n w : K) : List Edit → K → K → Bill → Bool → Bill
  | [],_,_,b,_ => b
  | e::es,d,r,b,f =>
    let p := parts n d r e
    forecast n w es p.parts p.retained (accrue b (price p (isWhole e) n w) f) false

def extracted (n w : K) : List Edit → K → K → Bill → Bool → Result Bill
  | [],_,_,b,_ => ok b
  | e::es,d,r,b,f => do
    let p ← rustParts n d r e
    let item ← replica.charge p (isWhole e) n w
    let next ← replica.accrue b item f
    extracted n w es p.parts p.retained next false

theorem forecastSpec (n w : K) (es : List Edit) (d r : K) (b : Bill) (f : Bool) :
    extracted n w es d r b f = ok (forecast n w es d r b f) := by
  induction es generalizing d r b f with
  | nil => rfl
  | cons e es ih => simp only [extracted,partsSpec,chargeSpec,accrueSpec,bind_ok,forecast,ih]

open Adaptive.TypedGraph.AdaptiveReplication
open scoped Classical
noncomputable section
structure Market where
  budget : K
  weight : K
  active : Layout
  bill : Layout → Bill

variable (m : Market)
def cost (x : Layout) := objective (m.bill x) m.weight
def fits (x : Layout) := (m.bill x).2.2.1.val ≤ m.budget.val
abbrev Best := Option (Layout × K)
def offer (b : Best) (x : Layout) : Best :=
  if fits m x then
    match b with
    | none => some (x,cost m x)
    | some (y,k) => if (cost m x).val < k.val ∨ ((cost m x).val = k.val ∧ x = m.active)
      then some (x,cost m x) else some (y,k)
  else b

/-- Left fold in Rust candidate order, including incumbent tie priority. -/
def scan : List Layout → Best → Result Best
  | [],b => ok b
  | x::xs,b => do
    let t := m.bill x
    let score ← replica.score t.1 t.2.1 t.2.2.2 m.weight
    let next ← replica.offer b x score (decide (x = m.active)) t.2.2.1 m.budget
    scan xs next

theorem offerSpec (b : Best) (x : Layout) :
    replica.offer b x (cost m x) (decide (x = m.active)) (m.bill x).2.2.1 m.budget =
    ok (offer m b x) := by
  have hf : (m.bill x).2.2.1 ≤ m.budget ↔ fits m x := Iff.rfl
  simp only [replica.offer,replica.fits,bind_ok,decide_eq_true_eq,hf,offer]
  split
  · rcases b with _|⟨y,k⟩
    · rfl
    have he : cost m x = k ↔ (cost m x).val = k.val :=
      ⟨by intro h; rw [h],fun h => UScalar.eq_of_val_eq h⟩
    by_cases l : (cost m x).val < k.val <;> by_cases e : (cost m x).val = k.val <;> simp [replica.prefer,he,l,e,bind_ok] <;> split <;> rfl
  · rfl

theorem scanSpec (xs : List Layout) (b : Best) :
    scan m xs b = ok (xs.foldl (offer m) b) := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    simp only [scan,scoreSpec,bind_ok,List.foldl_cons]
    rw [show objective (m.bill x) m.weight = cost m x from rfl,offerSpec,bind_ok,ih]

def Wins (x y : Layout) :=
  (cost m x).val ≤ (cost m y).val ∧
  ((cost m x).val = (cost m y).val → y = m.active → x = m.active)

theorem transWins {x y z} (a : Wins m x y) (b : Wins m y z) : Wins m x z := by
  unfold Wins at *
  exact ⟨by omega,fun h hz => a.2 (by omega) (b.2 (by omega) hz)⟩

def Valid (xs : List Layout) : Best → Prop
  | none => ∀ y ∈ xs, ¬fits m y
  | some (x,k) => k = cost m x ∧ x ∈ xs ∧ fits m x ∧ ∀ y ∈ xs, fits m y → Wins m x y

theorem preserve {xs b} (h : Valid m xs b) (x : Layout) :
    Valid m (x::xs) (offer m b x) := by
  have refl : ∀ y, Wins m y y := fun _ => ⟨le_rfl,fun _ a => a⟩
  unfold offer
  split
  next fit =>
    rcases b with _|⟨y,k⟩
    · exact ⟨rfl,.head _,fit,by
        intro z hz f
        rcases List.mem_cons.mp hz with rfl|l
        · exact refl _
        · exact (h z l f).elim⟩
    rcases h with ⟨rfl,mem,fy,win⟩
    dsimp only
    split
    next lt =>
      have xy : Wins m x y := ⟨by omega,by intro eq _; exact (lt.resolve_left (by omega)).2⟩
      refine ⟨rfl,.head _,fit,?_⟩
      intro z hz f
      rcases List.mem_cons.mp hz with rfl|l
      · exact refl _
      · exact transWins m xy (win z l f)
    next no =>
      refine ⟨rfl,.tail _ mem,fy,?_⟩
      intro z hz f
      rcases List.mem_cons.mp hz with rfl|l
      · exact ⟨by omega,fun eq a => (no (.inr ⟨eq.symm,a⟩)).elim⟩
      · exact win z l f
  next bad =>
    rcases b with _|⟨y,k⟩
    · simp only [Valid,List.mem_cons] at *
      rintro z (rfl|hz)
      · exact bad
      · exact h z hz
    rcases h with ⟨eq,mem,fy,win⟩
    refine ⟨eq,.tail _ mem,fy,?_⟩
    intro z hz f
    rcases List.mem_cons.mp hz with rfl|l
    · exact (bad f).elim
    · exact win z l f

def layouts : List Layout := [.whole,.page,.log,.differential]

/-- With no feasible entry the scan returns none. Otherwise its winner
    beats every feasible layout, including at the saturation boundary. -/
theorem optimal :
    match layouts.foldl (offer m) none with
    | none => ∀ y, ¬fits m y
    | some (x,k) => k = cost m x ∧ fits m x ∧ ∀ y, fits m y → Wins m x y
    := by
  have all : ∀ y, y ∈ layouts.reverse := by intro y; cases y <;> simp [layouts]
  have inv : ∀ (ys xs : List Layout) b, Valid m xs b →
      Valid m (ys.reverse ++ xs) (ys.foldl (offer m) b) := by
    intro ys
    induction ys with
    | nil => simp
    | cons y ys ih =>
      intro xs b h
      simpa using ih (y::xs) _ (preserve m h y)
  have h : Valid m layouts.reverse (layouts.foldl (offer m) none) := by
    simpa using inv layouts [] none (by simp [Valid])
  rcases eq : layouts.foldl (offer m) none with _|⟨x,k⟩ <;> rw [eq] at h
  · exact fun y => h y (all y)
  · exact ⟨h.1,h.2.2.1,fun y => h.2.2.2 y (all y)⟩

def quotePlan (x : Layout) (h : fits m x) : Forecast :=
  ⟨m.budget.val,fun y => (m.bill y).2.2.1.val,x,h⟩

theorem holdSpec (c : Control) (q : Forecast) :
    replica.hold (decide (q.staging c.active ≤ q.space)) (decide (q.winner ≠ c.active))
      (decide (c.pending = some q.winner)) =
    ok (decide (q.staging c.active ≤ q.space ∧ q.winner ≠ c.active ∧ c.pending ≠ some q.winner)) := by
  by_cases a : q.staging c.active ≤ q.space <;> by_cases b : q.winner = c.active <;>
    by_cases d : c.pending = some q.winner <;> simp_all [replica.hold]
  split <;> simp_all

/-- Rust decision before the fallible publication callback. -/
def decideStep (c : Control) (q : Forecast) : Result Control := do
  let wait ← replica.hold (decide (q.staging c.active ≤ q.space))
    (decide (q.winner ≠ c.active)) (decide (c.pending = some q.winner))
  if wait then ok ⟨c.active,some q.winner⟩ else ok ⟨q.winner,none⟩

theorem stepSpec (c : Control) (q : Forecast) :
    decideStep c q = ok (choose c q) := by
  simp only [decideStep,holdSpec,bind_ok,decide_eq_true_eq,choose,Adaptive.step]
  split <;> split <;> first | rfl | contradiction

theorem confirmed (c : Control) (q r : Forecast) (same : q.winner = r.winner) :
    (choose (choose c q) r).active = r.winner := by
  simp only [choose,Adaptive.step,request,same]
  split <;> simp

open Adaptive.TypedGraph
open PersistCollections RepeatedRecoveryCTL RecoveryCTL.Mode
open MigrationCTL (engine)
theorem optimalRecovery {x k} (found : scan m layouts none = ok (some (x,k)))
    (pending : Option Layout) :
    ∃ q : Forecast, q.winner = x ∧ q.space = m.budget.val ∧
      (∀ y, q.staging y = (m.bill y).2.2.1.val) ∧ (∀ y, fits m y → Wins m x y) ∧
      (let c : Control := ⟨m.active,pending⟩
       decideStep c q = ok (choose c q) ∧ q.staging (choose c q).active ≤ q.space ∧
       (¬fits m m.active ∨ pending = some x → (choose c q).active = x) ∧
       ∀ w p mode last, History c q (w,p,mode) last → ∀ kept : Bool,
        Above (MigrationCTL.version w (Replication.chosen p kept)) last ∧
        AG engine (w,p,recovered (Replication.chosen p kept)) (guarantee engine last)) := by
  have h := optimal m
  rw [scanSpec,Result.ok.injEq] at found
  rw [found] at h
  let q := quotePlan m x h.2.1
  refine ⟨q,rfl,rfl,fun _ => rfl,h.2.2,stepSpec _ _,feasible _ _,?_,fun _ _ _ _ hist kept => restartSafety hist kept⟩
  intro a
  simp only [choose,Adaptive.step,request,quotePlan,q]
  split
  next hold => exact (a.elim (fun bad => bad hold.1) hold.2.2).elim
  · rfl

/-- Adapter boundary: measured counts, edit drift and initial log state.
    A switch starts with no retained log depth and forces a rebase. -/
structure Sample where
  size : K
  width : K
  touched : K
  depth : K
  retained : K
  span : K
  base : K
  delta : K
  missing : Bool
  laterPatch : K
  remaining : Nat

variable (s : Sample)
def edits (active x : Layout) : List Edit :=
  let switched := decide (active ≠ x)
  let edit (first : Bool) : Edit :=
    match x with
    | .whole => .whole
    | .page => .page (first && switched) (pages s.size) s.touched
    | .log => .log s.span
    | .differential => .patch (first && (switched || s.missing)) s.base
        (if first then s.delta else s.laterPatch)
  edit true :: List.replicate s.remaining (edit false)

def startDepth (active x : Layout) := if active = x then s.depth else 0#u64
def zeroBill : Bill := (0#u64,0#u64,0#u64,0#u64)
def market (a : Layout) (space weight : K) : Market :=
  ⟨space,weight,a,fun x => forecast s.size s.width (edits s a x)
    (startDepth s a x) s.retained zeroBill true⟩

theorem priced (a x : Layout) (space weight : K) :
    (do
      let b ← extracted s.size s.width (edits s a x) (startDepth s a x) s.retained zeroBill true
      let k ← replica.score b.1 b.2.1 b.2.2.2 weight
      let f ← replica.fits b.2.2.1 space
      ok (k,f)) =
    ok (cost (market s a space weight) x,decide (fits (market s a space weight) x)) := by
  simp only [forecastSpec,bind_ok,scoreSpec,replica.fits]
  apply congrArg Result.ok
  refine Prod.ext rfl ?_
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rfl

theorem rejected (a : Layout) (space weight : K) :
    let t := market s a space weight
    scan t layouts none = ok none ↔ ∀ y, ¬fits t y := by
  intro t
  rw [scanSpec,Result.ok.injEq]
  have h := optimal t
  rcases eq : layouts.foldl (offer t) none with _|⟨x,k⟩ <;> rw [eq] at h
  · exact iff_of_true rfl h
  · exact iff_of_false (by simp) (fun all => all x h.2.1)

theorem fromSample (a : Layout) (space weight : K) {x k}
    (found : scan (market s a space weight) layouts none = ok (some (x,k))) (pending : Option Layout) :
    let t := market s a space weight
    ∃ q : Forecast, q.winner = x ∧ q.space = space.val ∧
      (∀ y, q.staging y = (t.bill y).2.2.1.val) ∧ (∀ y, fits t y → Wins t x y) ∧
      (let c : Control := ⟨a,pending⟩
       decideStep c q = ok (choose c q) ∧ q.staging (choose c q).active ≤ q.space ∧
       (¬fits t a ∨ pending = some x → (choose c q).active = x) ∧
       ∀ w p mode last, History c q (w,p,mode) last → ∀ kept : Bool,
        Above (MigrationCTL.version w (Replication.chosen p kept)) last ∧
        AG engine (w,p,recovered (Replication.chosen p kept)) (guarantee engine last)) :=
  optimalRecovery _ found pending

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaCost
