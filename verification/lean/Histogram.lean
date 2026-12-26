import CostProof

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Planner.Histogram
open PersistCollections Aeneas Aeneas.Std Result

abbrev Key := Std.U64
structure Entry where
  id : Key
  text : String

structure Bucket where
  first : Key
  last : Key
  count : Key
  members : List Entry

/-- Ghost members describe the frequency table before top-16 compression. -/
structure Stream where
  rows : List Entry
  pending : List Entry
  output : List Bucket

def adapter : planner.HistogramStream Stream where
  read_id s := match s.rows with
    | [] => ok (none,s)
    | x::xs => ok (some x.id,⟨xs,s.pending ++ [x],s.output⟩)
  emit s a b n := ok ⟨s.rows,[],s.output ++ [⟨a,b,n,s.pending⟩]⟩

def finish (a : Key) (xs : List Entry) := xs.foldl (fun _ x => x.id) a

theorem fill (xs pending : List Entry) (out : List Bucket) (d n last : Key) :
    let k := d.val-n.val
    ∃ m : Key, planner.fill_bucket_loop adapter ⟨xs,pending,out⟩ d n last =
      ok (⟨xs.drop k,pending ++ xs.take k,out⟩,m,finish last (xs.take k)) ∧
      m.val = n.val + (xs.take k).length := by
  induction xs generalizing pending n last with
  | nil =>
    unfold planner.fill_bucket_loop
    rw [loop]
    simp only [planner.fill_bucket_loop.body]
    split <;> exact ⟨n,by simp [adapter,finish],by simp⟩
  | cons x xs ih =>
    dsimp only
    unfold planner.fill_bucket_loop
    rw [loop]
    simp only [planner.fill_bucket_loop.body]
    split
    next small =>
      change n.val < d.val at small
      have bd := bound d
      obtain ⟨t,e,tv⟩ := addS n 1#u64 (by change n.val+1 < 18446744073709551616; unfold limit at bd; omega)
      change t.val = n.val+1 at tv
      obtain ⟨m,rec,mv⟩ := ih (pending ++ [x]) t x.id
      rw [show d.val-n.val = (d.val-t.val)+1 by omega]
      refine ⟨m,?_,by simp; simp at mv; omega⟩
      simpa only [planner.fill_bucket_loop,planner.fill_bucket_loop.body,adapter,uncurry,bind_ok,
        e,List.take_succ_cons,List.drop_succ_cons,List.append_assoc,List.cons_append,
        List.nil_append,finish,List.foldl_cons] using rec
    next ge =>
      change ¬ n.val < d.val at ge
      rw [show d.val-n.val = 0 by omega]
      exact ⟨n,by simp [finish],by simp⟩

/-- Independent equal-depth specification. The final chunk may be short. -/
inductive Blocks (d : Nat) : List Entry → List Bucket → Prop
  | nil : Blocks d [] []
  | cons (x : Entry) (xs : List Entry) (m : Key) (bs : List Bucket)
      (count : m.val = 1 + (xs.take (d-1)).length)
      (tail : Blocks d (xs.drop (d-1)) bs) :
      Blocks d (x::xs)
        (⟨x.id, finish x.id (xs.take (d-1)), m, x::xs.take (d-1)⟩::bs)

theorem drain (d : Key) (xs : List Entry) (out : List Bucket) :
    ∃ bs, planner.analyze_loop adapter ⟨xs,[],out⟩ d = ok ⟨[],[],out ++ bs⟩ ∧
      Blocks d.val xs bs := by
  induction len : xs.length using Nat.strong_induction_on generalizing xs out with
  | ind len ih =>
    unfold planner.analyze_loop
    rw [loop]
    cases xs with
    | nil => exact ⟨[],by simp [planner.analyze_loop.body,adapter],.nil⟩
    | cons x xs =>
      obtain ⟨m,h,v⟩ := fill xs [x] out d 1#u64 x.id
      let k := d.val-1
      let b : Bucket := ⟨x.id,finish x.id (xs.take k),m,x::xs.take k⟩
      obtain ⟨bs,rec,part⟩ := ih (xs.drop k).length (by simp at len ⊢; omega)
        (xs.drop k) (out ++ [b]) rfl
      refine ⟨b::bs,?_,.cons x xs m bs v part⟩
      simp only [planner.analyze_loop.body,List.nil_append,adapter,uncurry,bind_ok,planner.fill_bucket]
      simp only [adapter] at h
      simp only [h,bind_ok,uncurry]
      rw [List.append_assoc,List.cons_append,List.nil_append] at rec
      exact rec

theorem analyze (xs : List Entry) (n : Key) :
    ∃ bs, planner.analyze adapter ⟨xs,[],[]⟩ n = ok ⟨[],[],bs⟩ ∧
      Blocks (n.val ⌈/⌉ 64) xs bs := by
  unfold planner.analyze core.num.U64.div_ceil UScalar.div_ceil
  split
  next bad => contradiction
  next nz =>
    rw [bind_ok]
    have le : n.val ⌈/⌉ 64 ≤ n.val := (ceilDiv_le_iff_le_mul (by decide : 0 < 64)).2
      (Nat.le_mul_of_pos_left n.val (by decide))
    obtain ⟨bs,h,part⟩ := drain (UScalar.ofNatCore (ty := .U64) (n.val ⌈/⌉ 64)
      (lt_of_le_of_lt le n.hBounds)) xs []
    rw [UScalar.ofNatCore_val_eq] at part
    exact ⟨bs,h,part⟩

def Ordered (xs : List Entry) := xs.Pairwise fun a b => a.id.val < b.id.val

theorem span (x : Entry) (xs : List Entry) (ord : Ordered (x::xs)) :
    x.id.val + xs.length ≤ (finish x.id xs).val := by
  induction xs generalizing x with
  | nil => simp [finish]
  | cons y ys ih =>
    obtain ⟨lt,rest⟩ := List.pairwise_cons.mp ord
    have h := lt y (by simp)
    have t := ih y rest
    change x.id.val + (y::ys).length ≤ (finish y.id ys).val
    simp only [List.length_cons]
    omega

def Valid (b : Bucket) := 0 < b.count.val ∧ b.count.val ≤ b.last.val + 1 - b.first.val

variable {d : Nat} {xs : List Entry} {bs : List Bucket}

theorem partition (part : Blocks d xs bs) :
    bs.flatMap Bucket.members = xs ∧ (bs.map fun b => b.count.val).sum = xs.length := by
  induction part with
  | nil => simp
  | cons x xs m bs count tail ih =>
    simp [ih.1,ih.2,count]
    omega

theorem valid (part : Blocks d xs bs) (ord : Ordered xs) : ∀ b ∈ bs, Valid b := by
  induction part with
  | nil => simp
  | cons x xs m bs count tail ih =>
    obtain ⟨lt,rest⟩ := List.pairwise_cons.mp ord
    intro b mem
    rcases List.mem_cons.mp mem with rfl|mem
    · have s := span x (xs.take (d-1)) (List.pairwise_cons.mpr
        ⟨fun y hy => lt y (List.mem_of_mem_take hy),rest.take⟩)
      simp only [Valid]; omega
    · exact ih (rest.drop) b mem

theorem capacity (part : Blocks d xs bs) (pos : 0 < d) :
    bs.length ≤ xs.length ⌈/⌉ d := by
  induction part with
  | nil => simp
  | cons x xs m bs count tail ih =>
    simp only [List.length_cons,List.length_drop] at *
    by_contra! bad
    have h := (ceilDiv_le_iff_le_mul pos).mp (show (xs.length+1) ⌈/⌉ d ≤ bs.length by omega)
    have p : 0 < bs.length := by
      by_contra! z
      rw [show bs.length = 0 by omega,Nat.mul_zero] at h
      omega
    have le : xs.length - (d-1) ≤ d * (bs.length-1) := by
      rw [Nat.mul_sub,Nat.mul_one]; omega
    have := (ceilDiv_le_iff_le_mul pos).mpr le
    omega

theorem at_most_64 (part : Blocks (xs.length ⌈/⌉ 64) xs bs) : bs.length ≤ 64 := by
  by_cases empty : xs.length = 0
  · cases part with
    | nil => simp
    | cons => simp at empty
  have le := (ceilDiv_le_iff_le_mul (by decide : 0 < 64)).mp
    (le_refl (xs.length ⌈/⌉ 64))
  have pos : 0 < xs.length ⌈/⌉ 64 := by omega
  exact (capacity part pos).trans ((ceilDiv_le_iff_le_mul pos).mpr (by rw [Nat.mul_comm]; exact le))

def sample (b : Bucket) (v : Valid b) (a z : Key) : Sample :=
  ⟨b.first,b.last,b.count,if b.first < a then a else b.first,
    if z < b.last then z else b.last,v.1,v.2,
    by split <;> scalar_tac, by split <;> scalar_tac⟩

theorem clipped (b : Bucket) (v : Valid b) (a z : Key) :
    let s := sample b v a z
    planner.clip_bucket b.first b.last a z = ok (s.lo,s.hi) ∧
      s.lo.val = max b.first.val a.val ∧ s.hi.val = min b.last.val z.val := by
  simp only [sample,planner.clip_bucket]
  split_ifs <;> simp <;> scalar_tac

def samples (bs : List Bucket) (v : ∀ b ∈ bs, Valid b) (a z : Key) :=
  bs.attach.map fun b => sample b.val (v b.val b.property) a z

theorem stored (part : Blocks d xs bs) (v : ∀ b ∈ bs, Valid b) (a z : Key) :
    total (samples bs v a z) = xs.length := by
  rw [← (partition part).2]
  simp [total,samples,sample,Function.comp_def]

def key (n : Nat) : Key := UScalar.ofNatCore (min limit n)
  (Nat.lt_succ_of_le (min_le_left _ _))

theorem key_id (n : Key) : key n.val = n := by
  apply UScalar.eq_of_val_eq
  simp only [key,UScalar.ofNatCore_val_eq,min_eq_right (bound n)]

def generated (bs : List Bucket) (v : ∀ b ∈ bs, Valid b) (p : Predicate) :=
  samples bs v (key p.bounds.first) (key p.bounds.last)

open IndexMaintenance (Cache)

/-- The analyzed collection may be an older version. Only its iterator length
    and ordering matter. Live counts, bounds and posting sizes come from the
    current query. Hit estimates do not participate in path selection. -/
theorem analyze_to_plan {cfg : Composition.Config} {c : Cache} {p : Predicate}
    {s : State} {out : List Row} {backend : Persistence.Backend}
    (read : Persistence.Reads p backend s out) (trace : IndexMaintenance.Reach s.rows c)
    (old n a z : Key) (posting : Option Key) (layout : Layout)
    (ord : Ordered xs) (length : old.val = xs.length)
    (mode : cfg.stats = .histogram) (size : n.val = s.rows.length)
    (first : a.val = p.bounds.first) (last : z.val = p.bounds.last)
    (post : amount posting = postingSize s.rows c p) (hits : Predicate → Nat → Nat) :
    ∃ bs, ∃ v : ∀ b ∈ bs, Valid b, ∃ raw r h,
      planner.analyze adapter ⟨xs,[],[]⟩ old = ok ⟨[],[],bs⟩ ∧
      Blocks (xs.length ⌈/⌉ 64) xs bs ∧ bs.length ≤ 64 ∧
      (∀ b, ∀ mem : b ∈ bs, planner.clip_bucket b.first b.last a z =
        ok ((sample b (v b mem) a z).lo,(sample b (v b mem) a z).hi)) ∧
      histogramHint (samples bs v a z) old n = ok raw ∧
      measure layout n a z raw posting = ok (r,h) ∧
      planner.choose_path (request cfg.search) n (some r) h (HashLookup.key p).isSome
        (!c.pending.isEmpty) = ok (encode (Composition.plan cfg
          (costs layout (sampled (generated bs v) hits) s.rows.length) s.rows c p)) ∧
      ((planner.recovery_allowed (Planner.backend backend) (recovery cfg.recovery) = ok true ∧
        dispatch cfg s.rows c p n (some r) h = ok out) ↔ supported backend cfg.recovery) := by
  obtain ⟨bs,run,part⟩ := analyze xs old
  rw [length] at part
  have v := valid part ord
  have clip : generated bs v p = samples bs v a z := by
    rw [generated,← first,← last,key_id,key_id]
  have card : old.val = total (generated bs v p) := by rw [clip,stored part,length]
  obtain ⟨raw,r,h,estimate,m,i⟩ := histogram_inputs (generated bs v) hits old card
    mode size first last post layout
  rw [clip] at estimate
  exact ⟨bs,v,raw,r,h,run,part,at_most_64 part,
    fun b mem => (clipped b (v b mem) a z).1,estimate,m,extracted_plan i,
    after_restart read trace i⟩

/-- Pointwise semantics of the count table. A HashMap entry for the queried
    string defaults to zero and is incremented once per matching read. -/
def tally (text : String) : List Entry → Result Key
  | [] => ok 0#u64
  | x::xs => do
    let n ← tally text xs
    if x.text = text then planner.frequency_increment n else ok n

theorem tally_correct (text : String) (rows : List Entry) (fits : rows.length ≤ limit) :
    ∃ n, tally text rows = ok n ∧ n.val = (rows.filter (fun r => r.text == text)).length := by
  induction rows with
  | nil => exact ⟨_,rfl,rfl⟩
  | cons x xs ih =>
    rw [List.length_cons] at fits
    obtain ⟨n,hn,nv⟩ := ih (by omega)
    have le : n.val ≤ xs.length := nv ▸ List.length_filter_le _ _
    by_cases same : x.text = text
    · obtain ⟨z,hz,zv⟩ := addS n 1#u64 (by
        change n.val+1 < 18446744073709551616
        unfold limit at fits; omega)
      exact ⟨z,by simp [tally,hn,same,planner.frequency_increment,hz],
        by simp [same,zv,nv]⟩
    · exact ⟨n,by simp [tally,hn,same],by simp [same,nv]⟩

theorem frequencies (part : Blocks d xs bs) (fits : xs.length ≤ limit)
    (b : Bucket) (mem : b ∈ bs) (text : String) :
    ∃ n, tally text b.members = ok n ∧
      n.val = (b.members.filter (fun r => r.text == text)).length := by
  apply tally_correct
  rw [← (partition part).1] at fits
  have sub : b.members.Sublist (bs.flatMap Bucket.members) := by
    clear part fits
    induction bs with
    | nil => simp at mem
    | cons a rest ih =>
      rw [List.flatMap_cons]
      rcases List.mem_cons.mp mem with rfl|h
      · exact List.sublist_append_left _ _
      · exact (ih h).trans (List.sublist_append_right _ _)
  exact sub.length_le.trans fits

theorem average (sum distinct : Key) :
    ∃ n, planner.tail_average sum distinct = ok n ∧
      n.val = if distinct.val = 0 then 0 else sum.val ⌈/⌉ distinct.val := by
  unfold planner.tail_average
  split
  next zero => subst distinct; exact ⟨_,rfl,rfl⟩
  next nz =>
    have pos : distinct.val ≠ 0 := fun h => nz (UScalar.eq_of_val_eq h)
    unfold core.num.U64.div_ceil UScalar.div_ceil
    simp only [pos,↓reduceDIte,↓reduceIte]
    exact ⟨_,rfl,UScalar.ofNatCore_val_eq _⟩

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Planner.Histogram
