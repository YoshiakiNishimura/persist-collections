import ReplicaSlices
namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaStorage
open Aeneas Aeneas.Std Result
open Planner.Folding (source)
open scoped Classical
noncomputable section

abbrev Word := Std.U64
abbrev Size := Std.Usize

theorem replay (size l r : Size) (prior origin head : Word) :
    ∃ out, replica.replay_window size l r prior origin head = ok out ∧
      (out = none ↔ ¬(prior.val < origin.val ∧ origin.val ≤ head.val ∧ l.val+r.val ≤ size.val)) ∧
      ∀ e, out = some e → e.val = size.val-r.val ∧ l.val ≤ e.val := by
  simp only [replica.replay_window]
  split
  next h => have : origin.val ≤ prior.val := h; exact ⟨_,rfl,by simp; omega⟩
  split
  next h => have : head.val < origin.val := h; exact ⟨_,rfl,by simp; omega⟩
  split
  next h => have : size.val < r.val := h; exact ⟨_,rfl,by simp; omega⟩
  next h1 h2 h3 =>
    have : prior.val < origin.val := lt_of_not_ge h1
    have : origin.val ≤ head.val := le_of_not_gt h2
    have hr : r.val ≤ size.val := le_of_not_gt h3
    obtain ⟨e,sub,eq⟩ := Planner.subS size r (le_of_not_gt h3)
    rw [sub,bind_ok]
    split
    next h => have : e.val < l.val := h; exact ⟨_,rfl,by simp; omega⟩
    next h => have : l.val ≤ e.val := le_of_not_gt h; exact ⟨_,rfl,by simp; omega⟩

theorem classify (lock temp dir name width unique : Bool) :
    replica.classify lock temp dir name width unique =
      ok (if lock || temp then .Skip else if dir && name && width && unique then .Admit else .Reject) := by
  cases lock <;> cases temp <;> cases dir <;> cases name <;> cases width <;> cases unique <;> rfl

variable {T : Type}
abbrev Entry (T : Type) := Word × T
def choose : Option (Entry T) → Entry T → Option (Entry T)
  | none,x => some x
  | some y,x => if y.1.val ≥ x.1.val then some y else some x

theorem newest (xs : List (Entry T)) :
    replica.newest source xs = ok (xs.foldl choose none) := by
  unfold replica.newest
  apply Planner.Folding.run
  rintro (_|⟨i,y⟩) ⟨j,x⟩
  · rfl
  · change (if i ≥ j then ok (some (i,y)) else ok (some (j,x))) = _
    by_cases h : i.val ≥ j.val <;> simp [choose,h]

def Maximal (xs : List (Entry T)) : Option (Entry T) → Prop
  | none => xs = []
  | some x => x ∈ xs ∧ ∀ y ∈ xs, y.1.val ≤ x.1.val

theorem maxScan (xs acc : List (Entry T)) (b : Option (Entry T)) (h : Maximal acc b) :
    Maximal (acc ++ xs) (xs.foldl choose b) := by
  induction xs generalizing acc b with
  | nil => simpa using h
  | cons x xs ih =>
    rw [List.foldl_cons,← List.singleton_append,← List.append_assoc]
    apply ih
    rcases b with _|y
    · change acc = [] at h
      simp [choose,h,Maximal]
    rcases h with ⟨mem,all⟩
    simp only [choose]
    split
    next ge =>
      refine ⟨by simp [mem],?_⟩
      intro z hz
      rcases List.mem_append.mp hz with p|p
      · exact all z p
      · simpa [List.mem_singleton.mp p] using ge
    next lt =>
      refine ⟨by simp,?_⟩
      intro z hz
      rcases List.mem_append.mp hz with p|p
      · exact le_trans (all z p) (le_of_not_ge lt)
      · simp [List.mem_singleton.mp p]

theorem headSpec (xs : List (Entry T)) :
    ∃ out, replica.newest source xs = ok out ∧ Maximal xs out :=
  ⟨_,newest xs,maxScan xs [] none rfl⟩

/-- Payloads have already passed majority selection, frame and CRC checks. -/
abbrev Buffer := Slice Std.U8
structure Patch where
  left : Size
  right : Size
  origin : Word
  body : Buffer

def splice (old : List Std.U8) (p : Patch) :=
  old.take p.left.val ++ p.body.val ++ old.drop (old.length-p.right.val)

/-- The Vec splice is modeled by prefix, replacement and suffix.
    Accepted intermediate images must fit a Rust slice. -/
inductive Chain (head : Word) : Buffer → Word → List Patch → Buffer → Prop where
  | done (b i) : Chain head b i [] b
  | step {a b c : Buffer} {i : Word} {p : Patch} {ps : List Patch} {e : Size}
      (run : replica.replay_window a.len p.left p.right i p.origin head = ok (some e))
      (bytes : b.val = a.val.take p.left.val ++ p.body.val ++ a.val.drop e.val)
      (rest : Chain head b p.origin ps c) : Chain head a i (p::ps) c

theorem decode {head a i ps c} (h : Chain head a i ps c) :
    i.val ≤ head.val →
    ∀ p ∈ ps, i.val < p.origin.val ∧ p.origin.val ≤ head.val := by
  induction h with
  | done => simp
  | @step a b c i p ps e run bytes rest ih =>
    obtain ⟨out,eq,iff,post⟩ := replay a.len p.left p.right i p.origin head
    rw [run,Result.ok.injEq] at eq
    have cond := not_not.mp (mt iff.mpr (by rw [← eq]; simp))
    rintro _ x mem
    rcases List.mem_cons.mp mem with rfl|m
    · exact ⟨cond.1,cond.2.1⟩
    · have t := ih cond.2.1 x m
      exact ⟨lt_trans cond.1 t.1,t.2⟩

theorem replayExact {head a i ps c} (h : Chain head a i ps c) :
    c.val = ps.foldl splice a.val := by
  induction h with
  | done => rfl
  | @step a b c i p ps e run bytes rest ih =>
    obtain ⟨out,eq,_,post⟩ := replay a.len p.left p.right i p.origin head
    rw [run,Result.ok.injEq] at eq
    rw [ih,bytes,(post e eq.symm).1]
    rfl

open ByteWrite (Events exactWrite)
def slot (create sync : Bool) : replica.PrivateSlot (Events × ByteWrite.Bytes) where
  SlotFileInst := ⟨ByteWrite.device, fun s => ok (sync,s)⟩
  create s := ok (create,s)

theorem slotSpec (create sync : Bool) (es : Events) (name body trailer : Buffer) :
    ∃ done rest out, replica.stage_slot (slot create sync) (es,[]) name body trailer =
      ok (done,rest,out) ∧
      (if done then create = true ∧ sync = true ∧ out = name.val ++ body.val ++ trailer.val
       else ∃ tail, out ++ tail = name.val ++ body.val ++ trailer.val) := by
  cases create with
  | false =>
    refine ⟨false,es,[],?_,?_⟩
    · simp [replica.stage_slot,slot]
    · simp
  | true =>
    have bridge : replica.stage_slot (slot true sync) (es,[]) name body trailer =
        ByteWrite.drain sync es [] [name,body,trailer] := by
      obtain ⟨x,e1,b1,h1,_⟩ := exactWrite es [] name
      obtain ⟨y,e2,b2,h2,_⟩ := exactWrite e1 b1 body
      obtain ⟨z,e3,b3,h3,_⟩ := exactWrite e2 b2 trailer
      cases x <;> cases y <;> cases z <;>
        simp [replica.stage_slot,slot,replica.write_slot,ByteWrite.drain,writing.complete,h1,h2,h3]
    rw [bridge]
    obtain ⟨d,e,b,h,post⟩ := ByteWrite.blocks sync es [] [name,body,trailer]
    refine ⟨d,e,b,h,?_⟩
    simpa [ByteWrite.payload] using post

open ReplicaAdapter ReplicaCost ReplicaPipeline
open Adaptive.TypedGraph Adaptive.TypedGraph.AdaptiveReplication
open PersistCollections RepeatedRecoveryCTL RecoveryCTL.Mode
open MigrationCTL (Side engine)
open ReplicationUnits (Data Packed)
open Replication (chosen bundle)

/-- Arbitrary read_dir order, with one canonical entry for the durable
    generation. No assumption about which item the Rust fold picks. -/
theorem directoryRecovery {c q w p last}
    (h : History c q (w,p,running) last) (kept : Bool) (n : Nat)
    (xs : List (Entry T)) (target : Entry T)
    (listed : target ∈ xs)
    (id : target.1.val = if Replication.visible p kept then n+1 else n)
    (older : ∀ x ∈ xs, x ≠ target → x.1.val ≤ n ∧ x.1.val < target.1.val)
    (attrs : Side → Data) (ctx : Side → AdaptiveReplication.Context)
    (g : Packed (layout (ctx (chosen p kept)) (survivor c q (chosen p kept)))
      (bundle w n attrs (chosen p kept))) :
    let debris := (xs.filter fun x => decide (x ≠ target)).map fun x => x.1.val
    let side := chosen p kept
    let v := MigrationCTL.version w side
    replica.newest source xs = ok (some target) ∧
    ReplicationUnits.readHead target.1.val debris g v.number = some (attrs side,v) ∧
    v.value.Valid ∧ Above v last ∧ AG engine (w,p,running) (guarantee engine last) := by
  intro debris side v
  have old : ∀ i ∈ debris, i ≤ n := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
    obtain ⟨m,ne⟩ := List.mem_filter.mp hx
    exact (older x m (of_decide_eq_true ne)).1
  have read := adaptiveRecovery h kept n debris old attrs ctx g
  refine ⟨?_,by rw [id]; exact read.1,read.2.1,read.2.2.1,always h⟩
  obtain ⟨out,run,mx⟩ := headSpec xs
  cases out with
  | none => change xs=[] at mx; simp [mx] at listed
  | some y =>
    by_cases eq : y=target
    · rwa [eq] at run
    exact (not_lt_of_ge (mx.2 target listed) (older y mx.1 eq).2).elim

theorem deltaSpec (base next : Buf) :
    let l := common base.val next.val
    let r := suffixLen base.val next.val l
    (base.val = [] ∧ replica.base_delta base next = ok none) ∨
      (base.val ≠ [] ∧ ∃ k, replica.base_delta base next = ok (some (base.len,k)) ∧
        k.val = next.val.length-r-l) := by
  intro l r
  by_cases empty : base.val = []
  · exact .inl ⟨empty,by simp [replica.base_delta,empty]⟩
  obtain ⟨i,j,e,left,right,_,iv,jv,le,_,_,ve,_⟩ :=
    edit base.val next.val base.len next.len rfl rfl
  have computed := edges base next left right
  obtain ⟨end',sub,ev⟩ := Planner.subS next.len j (by
    have m := (prefixLaw (base.val.drop i.val).reverse (next.val.drop i.val).reverse).2.1
    unfold suffixLen at jv
    rw [← jv] at m
    simp at m
    change j.val ≤ next.val.length
    omega)
  change end'.val = next.val.length - j.val at ev
  obtain ⟨k,sub',kv⟩ := Planner.subS end' i (by omega)
  refine .inr ⟨empty,k,?_,?_⟩
  · simp [replica.base_delta,empty,computed,sub,sub']
  · rw [kv,ev,jv,iv]

/-- A private slot failure is strictly before the rename, including
    header-only and sync-error cases. The parent cannot retire the source. -/
theorem privateCut (five : Bool) (i : Nat) (inRange : i < if five then 5 else 3)
    (create sync : Bool) (es : Events) (name body trailer : Buffer)
    {c q w last} (h : History c q (w,MigrationCTL.Phase.pinned,running) last) (kept : Bool) :
    ∃ done rest out, replica.stage_slot (slot create sync) (es,[]) name body trailer =
      ok (done,rest,out) ∧
      (if done then create = true ∧ sync = true ∧ out = name.val ++ body.val ++ trailer.val
       else (∃ tail, out ++ tail = name.val ++ body.val ++ trailer.val) ∧
         replica.publish ReplicaAdapter.device (i+1,[]) five =
           ok (.Rejected,0,(before five).take (i+2)) ∧
         let cut := phase w five (i+1)
         chosen cut kept = .source ∧ ∃ bound, History c q (w,cut,running) bound ∧
           Above (MigrationCTL.version w .source) bound ∧
           AG engine (w,cut,recovered .source) (guarantee engine bound)) := by
  obtain ⟨done,rest,out,run,safe⟩ := slotSpec create sync es name body trailer
  refine ⟨done,rest,out,run,?_⟩
  cases done
  · have len : i+2 ≤ (before five).length := by cases five <;> simp [before] at * <;> omega
    have fail : outcome five (i+1) = .Rejected := by simp [outcome,show i+1 < (before five).length by omega]
    have sourceEq : chosen (phase w five (i+1)) kept = .source := by
      simp [Replication.chosen,ReplicaAdapter.visible,fail]
    refine ⟨safe,?_,sourceEq,?_⟩
    · rw [publication,fail,List.take_append_of_le_length len,
        Nat.sub_eq_zero_of_le (by omega : i+1 ≤ (before five).length+2)]
    · have cert := atCut h five kept (i+1)
      dsimp only at cert
      rw [sourceEq] at cert
      exact cert
  · exact safe

theorem historySum (blocks : List Buf) :
    folding.sum source (blocks.map (fun x => cap x.val.length)) =
      ok (Planner.Folding.checked (blocks.map (fun x => x.val.length)).sum) := by
  rw [Planner.Folding.sum,List.map_map]
  have eq : ∀ x : Buf, (cap x.val.length).val = x.val.length :=
    fun x => min_eq_right (fits64 x.len)
  congr 3
  apply List.map_congr_left
  intro x _
  exact eq x

def retained (base : Buf) (ps : List Patch) := base :: ps.map Patch.body

/-- Supply depth and checked history from the same accepted log as the
    recovered bytes. A differential image has at most one patch. -/
theorem storedPlan (r : Raw) (base old new : Buf) (ps : List Patch)
    (prior head : Word) (ordered : prior.val ≤ head.val)
    (chain : Chain head base prior ps old)
    (diff five : Bool) (length : ps.length ≤ if diff then 1 else 32)
    (prev : Option (N × N)) (pending : Option Layout) (n : Nat)
    (total : Word) (sum : folding.sum source ((retained base ps).map (fun x => cap x.val.length)) =
      ok (some total)) :
    let raw := {r with history := total, depth := cap (ps.length+1)}
    let active : Layout := if diff then .differential else .log
    let image := if diff then base.val else []
    let obs := input raw old.val new.val image (chunks old.val new.val) five prev
    let c : Control := ⟨active,pending⟩
    old.val = ps.foldl splice base.val ∧
    (∀ p ∈ ps, prior.val < p.origin.val ∧ p.origin.val ≤ head.val) ∧
    (∀ k, (observed obs k).depth.val = ps.length+1 ∧
      (observed obs k).retained.val = ((retained base ps).map fun x => x.val.length).sum) ∧
    ∃ space, let t := roundMarket active obs space
      ((∀ y, ¬fits t y) ∧ ∀ result, execute active obs pending result = ok (c,false)) ∨
      (∃ q : Forecast, (∀ y, fits t y → Wins t q.winner y) ∧ Readable c q ∧
        ∀ w last, History c q (w,MigrationCTL.Phase.pinned,running) last → ∀ kept : Bool,
        let p := phase w five n
        ∃ bound, History c q (w,p,running) bound ∧
          Above (MigrationCTL.version w (chosen p kept)) bound ∧
          AG engine (w,p,recovered (chosen p kept)) (guarantee engine bound)) := by
  intro raw active image obs c
  rw [historySum,Result.ok.injEq,Planner.Folding.checked] at sum
  split at sum
  next h =>
    have amount := Planner.Folding.checked_val _ h
    have depth : ps.length+1 ≤ Planner.limit := by
      unfold Planner.limit; cases diff <;> simp at length <;> omega
    have weight := Option.some.inj sum
    rw [weight] at amount
    refine ⟨replayExact chain,decode chain ordered,fun _ => ⟨min_eq_right depth,amount⟩,?_⟩
    let b := if diff then base else Slice.new Std.U8
    have val : b.val = image := by cases diff <;> simp [b,image]
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,space,_,plans⟩ :=
      sliceEndToEnd raw old new b five prev active pending n
    rw [val] at plans
    refine ⟨space,?_⟩
    rcases plans with reject | ⟨q,best,_,_,read,recov⟩
    · exact .inl reject
    · exact .inr ⟨q,best,read,recov⟩
  · contradiction

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaStorage
