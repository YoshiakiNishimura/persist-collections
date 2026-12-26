import Planner

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Planner
open PersistCollections Aeneas Aeneas.Std Result
abbrev limit := 18446744073709551615
theorem bound (x : Std.U64) : x.val ≤ limit := Nat.le_of_lt_succ x.hBounds

theorem sat (x y : Std.U64) :
    (core.num.U64.saturating_add x y).val = min limit (x.val + y.val) := by
  simp only [core.num.U64.saturating_add,UScalar.saturating_add,UScalar.val,BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by scalar_tac)]
  rw [UScalar.max_UScalarTy_U64_eq,U64.max_eq]

theorem widen (x : Std.U64) : (UScalar.cast .U128 x).val = x.val := by
  rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt]
  exact lt_of_le_of_lt (bound x) (by decide)

theorem narrow (x : Std.U128) (h : x.val ≤ limit) :
    (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt]
  exact Nat.lt_succ_of_le h

theorem product (x y : Std.U64) : ∃ z : Std.U128,
    UScalar.cast .U128 x * UScalar.cast .U128 y = ok z ∧ z.val = x.val*y.val := by
  change ∃ z, UScalar.mul _ _ = ok z ∧ _
  rw [UScalar.mul,UScalar.tryMk,UScalar.tryMkOpt]
  split
  · exact ⟨_,rfl,by simp⟩
  next h =>
    simp [UScalar.check_bounds] at h
    have := Nat.mul_le_mul (bound x) (bound y)
    unfold limit at *
    omega

theorem scale_spec (a b d : Std.U64) (pos : 0 < d.val) (small : a.val ≤ d.val ∨ b.val ≤ d.val) :
    ∃ k : Std.U64, planner.scale_count a b d = ok k ∧ k.val = (a.val*b.val) ⌈/⌉ d.val := by
  obtain ⟨z,m,v⟩ := product a b
  have le : (a.val*b.val) ⌈/⌉ d.val ≤ limit := by
    rw [ceilDiv_le_iff_le_mul pos]
    rcases small with h|h
    · exact Nat.mul_le_mul h (bound b)
    · rw [Nat.mul_comm a.val]; exact Nat.mul_le_mul h (bound a)
  simp only [planner.scale_count,lift,bind_ok,m,core.num.U128.div_ceil,UScalar.div_ceil]
  split
  next h => rw [widen] at h; omega
  simp only [bind_ok]
  refine ⟨_,rfl,?_⟩
  rw [narrow] <;> simp only [UScalar.ofNatCore_val_eq,v,widen]
  assumption

def rangeNat (s k : Nat) (stream buf : Bool) :=
  min limit (s+k+(if stream then 0 else if buf then k else s))

theorem range_spec (s k : Std.U64) (stream buf : Bool) :
    ∃ z : Std.U64, planner.range_cost s k stream buf = ok z ∧
      z.val = rangeNat s.val k.val stream buf := by
  cases stream <;> cases buf <;> simp [planner.range_cost,lift,sat,rangeNat] <;> omega

def hashNat (s k : Nat) (owned : Bool) :=
  min limit ((if owned then min limit (s+2) else 2)*k+1)

theorem hash_cost_spec (s k : Std.U64) (owned : Bool) :
    ∃ z : Std.U64, planner.hash_cost s k owned = ok z ∧ z.val = hashNat s.val k.val owned := by
  let u := if owned then core.num.U64.saturating_add s 2#u64 else 2#u64
  have uv : u.val = (if owned then min limit (s.val+2) else 2) := by
    cases owned <;> simp [u,sat]
  obtain ⟨z,m,v⟩ := product u k
  unfold planner.hash_cost hashNat
  rw [← uv,← v]
  have hu : (if owned then ok (core.num.U64.saturating_add s 2#u64) else ok 2#u64) = ok u := by cases owned <;> rfl
  simp only [hu,bind_ok,lift,m]
  have mx : core.num.U64.MAX.val = limit := by decide
  split
  next h =>
    change (UScalar.cast .U128 core.num.U64.MAX).val ≤ z.val at h
    rw [widen,mx] at h
    exact ⟨_,rfl,by rw [mx]; omega⟩
  next h =>
    change ¬(UScalar.cast .U128 core.num.U64.MAX).val ≤ z.val at h
    rw [widen,mx] at h
    exact ⟨_,rfl,by rw [sat,narrow z (by omega)]; rfl⟩

theorem subS {t : UScalarTy} (x y : UScalar t) (h : y.val ≤ x.val) :
    ∃ z : UScalar t, x-y = ok z ∧ z.val = x.val-y.val := by
  change ∃ z, UScalar.sub x y = ok z ∧ _
  rw [UScalar.sub]
  split
  · omega
  · refine ⟨_,rfl,?_⟩
    simp only [UScalar.val,BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) x.hBounds)

theorem addS {t : UScalarTy} (x y : UScalar t) (h : x.val+y.val < 2^t.numBits) :
    ∃ z : UScalar t, x+y = ok z ∧ z.val = x.val+y.val := by
  change ∃ z, UScalar.add x y = ok z ∧ _
  rw [UScalar.add,UScalar.tryMk,UScalar.tryMkOpt]
  split
  · exact ⟨_,rfl,by simp⟩
  next bad => simp [UScalar.check_bounds] at bad; omega

theorem upper_spec (n a b : Std.U64) :
    ∃ z : Std.U64, planner.upper_count n a b = ok z ∧ z.val = min n.val (b.val+1-a.val) := by
  unfold planner.upper_count
  split
  next h => change b.val < a.val at h; exact ⟨_,rfl,by simp; omega⟩
  next h =>
    change ¬ b.val < a.val at h
    obtain ⟨d,e,v⟩ := subS b a (by omega)
    have := bound n
    simp [e,lift,sat,v]
    split <;> simp_all [sat] <;> omega

theorem seek_loop (n steps : Std.U64) (room : steps.val + Nat.clog 2 n.val ≤ limit) :
    ∃ z : Std.U64, planner.seek_cost_loop n steps = ok z ∧ z.val = steps.val + Nat.clog 2 n.val := by
  induction size : n.val using Nat.strong_induction_on generalizing n steps with
  | ind size ih =>
    unfold planner.seek_cost_loop
    rw [loop]
    simp only [planner.seek_cost_loop.body]
    split
    next big =>
      change 1 < n.val at big
      obtain ⟨d,m,dv⟩ := subS n 1#u64 (show 1 ≤ n.val by omega)
      have half : ∃ q : Std.U64, d / 2#u64 = ok q ∧ q.val = d.val / 2 := by
        change ∃ q, UScalar.div d 2#u64 = ok q ∧ _
        rw [UScalar.div,ite_eq_left_iff.mpr (fun h => False.elim (h (by decide)))]
        exact ⟨_,rfl,rfl⟩
      obtain ⟨q,e,qv⟩ := half
      have bn := bound n
      change d.val = n.val - 1 at dv
      obtain ⟨t,a,tv⟩ := addS q 1#u64 (by change q.val+1 < 18446744073709551616; unfold limit at bn; omega)
      change t.val = q.val+1 at tv
      have log : Nat.clog 2 n.val = Nat.clog 2 t.val + 1 := by
        rw [Nat.clog_of_one_lt (by decide : 1 < 2) big,show (n.val+2-1)/2 = t.val by omega]
      have inc : (core.num.U64.saturating_add steps 1#u64).val = steps.val+1 := by
        rw [sat]; change min limit (steps.val+1) = _; omega
      simp only [m,e,a,bind_ok,lift]
      obtain ⟨z,h,hv⟩ := ih t.val (by omega) t (core.num.U64.saturating_add steps 1#u64) (by omega) rfl
      exact ⟨z,by simpa only [planner.seek_cost_loop,planner.seek_cost_loop.body,lift,bind_ok] using h,by rw [← size,log,hv,inc]; omega⟩
    next small =>
      change ¬ 1 < n.val at small
      exact ⟨steps,by simp only [bind_ok],by rw [← size,Nat.clog_of_right_le_one (by omega)]; omega⟩

theorem seek_spec (n : Std.U64) :
    ∃ z : Std.U64, planner.seek_cost n = ok z ∧ z.val = Nat.clog 2 n.val := by
  have h : Nat.clog 2 n.val ≤ 64 := Nat.clog_le_of_le_pow n.hBounds.le
  simpa using seek_loop n 0#u64 (by simp; unfold limit; omega)

def edges (a b n l r : Nat) :=
  (if l = a then 1 else 0) + (if 1 < n ∧ r = b then 1 else 0)

def bucketNat (a b n l r : Nat) :=
  let e := edges a b n l r
  if r < l then 0 else if n ≤ 2 then e else
    e + ((n-2)*(r+1-l-e)) ⌈/⌉ (b-a-1)

theorem bucket_spec (a b n l r : Std.U64) (fit : n.val ≤ b.val+1-a.val)
    (low : a.val ≤ l.val) (high : r.val ≤ b.val) :
    ∃ z : Std.U64, planner.bucket_count a b n l r = ok z ∧
      z.val = bucketNat a.val b.val n.val l.val r.val := by
  unfold planner.bucket_count bucketNat
  split
  next h =>
    change r.val < l.val at h
    exact ⟨_,rfl,by simp [h]⟩
  next h =>
    change ¬ r.val < l.val at h
    let x := if l = a then 1#u64 else 0#u64
    have hx : (if l = a then ok 1#u64 else ok 0#u64) = ok x := by unfold x; split <;> rfl
    have xv : x.val = if l.val = a.val then 1 else 0 := by
      by_cases same : l = a
      · simp [x,same]
      · simp [x,same,show l.val ≠ a.val from fun h => same (UScalar.eq_of_val_eq h)]
    have he : ∃ e : Std.U64,
        (if n > 1#u64 then if r = b then x + 1#u64 else ok x else ok x) = ok e ∧
        e.val = edges a.val b.val n.val l.val r.val := by
      unfold edges
      split
      next big =>
        change 1 < n.val at big
        split
        next eq =>
          obtain ⟨e,add,v⟩ := addS x 1#u64 (by change x.val+1 < 18446744073709551616; split_ifs at xv <;> omega)
          exact ⟨e,add,by simp [v,xv,big,eq]⟩
        next ne => exact ⟨x,rfl,by simp [xv]; exact fun _ h => ne (UScalar.eq_of_val_eq h)⟩
      next small =>
        change ¬ 1 < n.val at small
        exact ⟨x,rfl,by simp [xv,small]⟩
    obtain ⟨e,eq,ev⟩ := he
    rw [hx,bind_ok,eq,bind_ok]
    simp only [h,↓reduceIte,← ev]
    split
    next small =>
      change n.val ≤ 2 at small
      exact ⟨_,rfl,by simp [small]⟩
    next big =>
      change ¬ n.val ≤ 2 at big
      have size : e.val ≤ r.val+1-l.val ∧ r.val+1-l.val-e.val ≤ b.val-a.val-1 ∧ e.val ≤ 2 := by
        unfold edges at ev
        split_ifs at ev <;> omega
      have br := bound r
      obtain ⟨t,at1,tv⟩ := addS (UScalar.cast .U128 r) 1#u128 (by rw [widen]; scalar_tac)
      rw [widen] at tv
      change t.val = r.val+1 at tv
      obtain ⟨u,au,uv⟩ := subS t (UScalar.cast .U128 l) (by rw [widen]; omega)
      rw [widen] at uv
      obtain ⟨v,av,vv⟩ := subS u (UScalar.cast .U128 e) (by rw [widen]; omega)
      rw [widen] at vv
      have bb := bound b
      have iv := narrow v (by omega)
      obtain ⟨m,am,mv⟩ := subS n 2#u64 (show 2 ≤ n.val by omega)
      obtain ⟨w,aw,wv⟩ := subS b a (by omega)
      obtain ⟨d,ad,dv⟩ := subS w 1#u64 (show 1 ≤ w.val by omega)
      change d.val = w.val-1 at dv
      change m.val = n.val-2 at mv
      have pos : 0 < d.val := by omega
      obtain ⟨q,aq,qv⟩ := scale_spec m (UScalar.cast .U64 v) d pos (.inr (by omega))
      have le : q.val ≤ m.val := by
        rw [qv,ceilDiv_le_iff_le_mul pos,Nat.mul_comm m.val]
        exact Nat.mul_le_mul_right _ (by omega)
      have bn := bound n
      obtain ⟨z,az,zv⟩ := addS e q (by change e.val+q.val < 18446744073709551616; unfold limit at bn; omega)
      simp only [lift,bind_ok,at1,au,av,am,aw,ad,aq,az]
      exact ⟨z,rfl,by simp only [big,↓reduceIte,zv,qv,iv,vv,uv,tv,mv,dv,wv]⟩

open IndexMaintenance (Cache)

structure Layout where
  streaming : Bool
  buffered : Bool
  owned : Bool

def costs (layout : Layout) (summary : Statistics.Summary) (n : Nat) : Composition.Costs :=
  ⟨summary, fun k => some (rangeNat (Nat.clog 2 n) k layout.streaming layout.buffered),
    fun k => some (hashNat (Nat.clog 2 n) k layout.owned)⟩

def postingSize (rows : List Row) (c : Cache) (p : Predicate) : Option Nat :=
  match c.pending, HashLookup.key p with
  | [], some t => some (rows.filter (fun (r : Row) => c.index r.id t)).length
  | _, _ => none

def measure (layout : Layout) (n a b : Std.U64) (hint posting : Option Std.U64) :
    Result (Std.U64 × Option Std.U64) := do
  let upper ← planner.upper_count n a b
  let k ← planner.candidate_count upper (a.val == 0 && b.val == maxId) hint
  let seek ← planner.seek_cost n
  let r ← planner.range_cost seek k layout.streaming layout.buffered
  match posting with
  | none => ok (r,none)
  | some m => do
    let h ← planner.hash_cost seek m layout.owned
    ok (r,some h)

variable {cfg : Composition.Config} {rows : List Row} {c : Cache} {p : Predicate}
    {n a b : Std.U64} {hint posting : Option Std.U64}
    {layout : Layout} {summary : Statistics.Summary}

structure Observations (cfg : Composition.Config) (layout : Layout) (summary : Statistics.Summary)
    (rows : List Row) (c : Cache) (p : Predicate) (n a b : Std.U64)
    (hint posting : Option Std.U64) : Prop where
  size : n.val = rows.length
  first : a.val = p.bounds.first
  last : b.val = p.bounds.last
  provider : amount hint = (Composition.estimate rows c p (costs layout summary rows.length)
    (effective c cfg.stats)).map Statistics.Estimate.candidates
  postingSizeEq : amount posting = postingSize rows c p

theorem measured_inputs (obs : Observations cfg layout summary rows c p n a b hint posting) :
    ∃ r h, measure layout n a b hint posting = ok (r,h) ∧
      Inputs cfg (costs layout summary rows.length) rows c p n (some r) h := by
  obtain ⟨u,eu,uv⟩ := upper_spec n a b
  rw [obs.size,obs.first,obs.last] at uv
  have norm := normalized_input (cfg := cfg) u hint uv obs.provider
  have success (f : Bool) : ∃ k, planner.candidate_count u f hint = ok k := by
    cases hint <;> cases f <;> simp [planner.candidate_count] ; split <;> exact ⟨_,rfl⟩
  obtain ⟨k,ek⟩ := success (p.bounds.first == 0 && p.bounds.last == maxId)
  ·
    simp only [ek,bind_ok,Result.ok.injEq] at norm
    obtain ⟨s,es,sv⟩ := seek_spec n
    rw [obs.size] at sv
    obtain ⟨r,er,rv⟩ := range_spec s k layout.streaming layout.buffered
    rw [sv,norm] at rv
    have post := obs.postingSizeEq
    simp only [measure,eu,obs.first,obs.last,ek,es,er,bind_ok]
    cases posting with
    | none =>
      refine ⟨r,none,rfl,obs.size,by simp [costs,amount,number,rv],?_,?_⟩
      · cases e : c.pending <;> cases f : HashLookup.key p <;>
          simp_all [postingSize,hashInput,amount]
      · cases e : c.pending <;> cases f : HashLookup.key p <;>
          simp_all [postingSize,Composition.canHash,amount]
    | some m =>
      obtain ⟨h,eh,hv⟩ := hash_cost_spec s m layout.owned
      refine ⟨r,some h,by simp [eh],obs.size,by simp [costs,amount,number,rv],?_,by simp⟩
      cases e : c.pending <;> cases f : HashLookup.key p <;>
        simp [postingSize,e,f,amount,number] at post
      simp [hashInput,e,f,amount,number,hv,sv,post,costs]

theorem measured_restart {s : State} {out : List Row} {backend : Persistence.Backend}
    (read : Persistence.Reads p backend s out) (trace : IndexMaintenance.Reach s.rows c)
    (obs : Observations cfg layout summary s.rows c p n a b hint posting) :
    ∃ r h, measure layout n a b hint posting = ok (r,h) ∧
      planner.choose_path (request cfg.search) n (some r) h (HashLookup.key p).isSome
        (!c.pending.isEmpty) = ok (encode (Composition.plan cfg (costs layout summary s.rows.length)
          s.rows c p)) ∧
      ((planner.recovery_allowed (Planner.backend backend) (recovery cfg.recovery) = ok true ∧
        dispatch cfg s.rows c p n (some r) h = ok out) ↔ supported backend cfg.recovery) := by
  obtain ⟨r,h,m,i⟩ := measured_inputs obs
  exact ⟨r,h,m,extracted_plan i,after_restart read trace i⟩

/-- Clipped endpoints are supplied by the Rust iterator. Even a stale bucket
    has distinct IDs and therefore fits in its own original interval. -/
structure Sample where
  first : Std.U64
  last : Std.U64
  count : Std.U64
  lo : Std.U64
  hi : Std.U64
  positive : 0 < count.val
  fits : count.val ≤ last.val+1-first.val
  low : first.val ≤ lo.val
  high : hi.val ≤ last.val

def Sample.value (x : Sample) :=
  bucketNat x.first.val x.last.val x.count.val x.lo.val x.hi.val

theorem Sample.bounded (x : Sample) : x.value ≤ x.count.val := by
  have fit := x.fits
  have low := x.low
  have high := x.high
  have pos := x.positive
  unfold value bucketNat
  dsimp only
  split
  · omega
  split
  · unfold edges; split_ifs <;> omega
  next big =>
    let e := edges x.first.val x.last.val x.count.val x.lo.val x.hi.val
    have he : e ≤ 2 ∧ x.hi.val+1-x.lo.val-e ≤ x.last.val-x.first.val-1 := by
      unfold e edges; split_ifs <;> omega
    have le : ((x.count.val-2)*(x.hi.val+1-x.lo.val-e)) ⌈/⌉
        (x.last.val-x.first.val-1) ≤ x.count.val-2 := by
      rw [ceilDiv_le_iff_le_mul (by omega),Nat.mul_comm (x.count.val-2)]
      exact Nat.mul_le_mul_right _ he.2
    exact (Nat.add_le_add he.1 le).trans (by omega)

def total (xs : List Sample) := (xs.map fun x => x.count.val).sum
def predicted (xs : List Sample) := (xs.map Sample.value).sum

def accumulate : List Sample → Result Std.U64
  | [] => ok 0#u64
  | x::xs => do
    let previous ← accumulate xs
    let k ← planner.bucket_count x.first x.last x.count x.lo x.hi
    previous + k

theorem accumulated (xs : List Sample) (fits : total xs ≤ limit) :
    ∃ z : Std.U64, accumulate xs = ok z ∧ z.val = predicted xs ∧ z.val ≤ total xs := by
  induction xs with
  | nil => exact ⟨_,rfl,by simp [predicted,total]⟩
  | cons x xs ih =>
    have t : total (x::xs) = x.count.val + total xs := by simp [total]
    rw [t] at fits ⊢
    obtain ⟨prev,hp,pv,le⟩ := ih (by omega)
    obtain ⟨k,hk,kv⟩ := bucket_spec _ _ _ _ _ x.fits x.low x.high
    change k.val = x.value at kv
    have := x.bounded
    obtain ⟨z,hz,zv⟩ := addS prev k (by change prev.val+k.val < 18446744073709551616; unfold limit at fits; omega)
    exact ⟨z,by simp [accumulate,hp,hk,hz],by simp [predicted,zv,kv,pv,Nat.add_comm],by omega⟩

def histogramHint (xs : List Sample) (old live : Std.U64) : Result (Option Std.U64) := do
  if old.val = 0 then ok none else
    let k ← accumulate xs
    let scaled ← planner.scale_count k live old
    ok (some scaled)

def histogramNat (xs : List Sample) (live : Nat) : Option Nat :=
  if total xs = 0 then none else some ((predicted xs * live) ⌈/⌉ total xs)

theorem histogram_spec (xs : List Sample) (old live : Std.U64) (size : old.val = total xs) :
    ∃ raw, histogramHint xs old live = ok raw ∧ amount raw = histogramNat xs live.val := by
  unfold histogramHint histogramNat
  rw [← size]
  split
  · exact ⟨none,rfl,rfl⟩
  next nz =>
    obtain ⟨k,hk,kv,le⟩ := accumulated xs (size ▸ bound old)
    obtain ⟨z,hz,zv⟩ := scale_spec k live old (by omega) (.inl (by omega))
    exact ⟨some z,by simp [hk,hz],by simp [amount,number,zv,kv]⟩

/-- A query-specific view of the sampled buckets. Hit estimates are advisory
    and do not enter path selection. -/
def sampled (samples : Predicate → List Sample) (hits : Predicate → Nat → Nat) :
    Statistics.Summary := fun pred live =>
  (histogramNat (samples pred) live).map fun k => ⟨k,hits pred live⟩

theorem histogram_inputs (samples : Predicate → List Sample) (hits : Predicate → Nat → Nat)
    (old : Std.U64) (stored : old.val = total (samples p))
    (mode : cfg.stats = .histogram) (size : n.val = rows.length)
    (first : a.val = p.bounds.first) (last : b.val = p.bounds.last)
    (post : amount posting = postingSize rows c p) (layout : Layout) :
    ∃ raw r h, histogramHint (samples p) old n = ok raw ∧
      measure layout n a b raw posting = ok (r,h) ∧
      Inputs cfg (costs layout (sampled samples hits) rows.length) rows c p n (some r) h := by
  obtain ⟨raw,hr,v⟩ := histogram_spec (samples p) old n stored
  refine ⟨raw,?_⟩
  have obs : Observations cfg layout (sampled samples hits) rows c p n a b raw posting := by
    refine ⟨size,first,last,?_,post⟩
    rw [mode,v,size]
    simp [effective,Composition.estimate,costs,sampled]
    cases histogramNat (samples p) rows.length <;> rfl
  obtain ⟨r,h,m,i⟩ := measured_inputs obs
  exact ⟨r,h,hr,m,i⟩

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Planner
