import ReplicaSlices
namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaVote
open Aeneas Aeneas.Std Result
abbrev Item := Option (alloc.vec.Vec Std.U8)
abbrev Slots := Slice Item
abbrev Index := Std.Usize
abbrev Payload := List UInt8
def raw (xs : List Std.U8) : Payload := xs.map fun x => UInt8.ofNat x.val
def value (x : Item) := x.map fun y => raw y.val
def lookup (s : Slots) (i : Option Index) := i.bind fun k => (s.val[k.val]?).bind value
theorem inc (x : Index) (h : x.val+1 < 2^UScalarTy.Usize.numBits) :
    ∃ z : Index, x+1#usize = ok z ∧ z.val = x.val+1 := by
  change ∃ z, UScalar.add x 1#usize = ok z ∧ _
  rw [UScalar.add,UScalar.tryMk,UScalar.tryMkOpt]
  split
  · exact ⟨_,rfl,by simp⟩
  next bad => simp [UScalar.check_bounds] at bad; exact ((not_le_of_gt h) bad).elim

theorem rawInj (a b : List Std.U8) : raw a = raw b ↔ a=b := by
  have one : ∀ i j : Std.U8, UInt8.ofNat i.val = UInt8.ofNat j.val ↔ i=j := by
    intro i j
    constructor
    · intro eq
      have t := congrArg UInt8.toNat eq
      apply UScalar.eq_of_val_eq
      simpa [UInt8.toNat_ofNat,Nat.mod_eq_of_lt (show i.val < 256 from i.hBounds),
        Nat.mod_eq_of_lt (show j.val < 256 from j.hBounds)] using t
    · rintro rfl; rfl
  induction a generalizing b with
  | nil => cases b <;> simp [raw]
  | cons x xs ih =>
    cases b with
    | nil => simp [raw]
    | cons y ys => simp only [raw,List.map_cons,List.cons.injEq,one]; exact and_congr Iff.rfl (ih _)

theorem cursor (s : Slots) (i : Index) (x : Item) (xs : List Item)
    (h : s.val.drop i.val = x::xs) :
    i < s.len ∧ Slice.index_usize s i = ok x ∧ s.val[i.val]? = some x ∧
    s.val.drop (i.val+1) = xs := by
  have get : s.val[i.val]? = some x := by rw [← List.head?_drop,h]; rfl
  have size := congrArg List.length h
  simp only [List.length_drop,List.length_cons] at size
  refine ⟨show i.val < s.val.length by omega,by simp [Slice.index_usize,get],get,?_⟩
  rw [← List.drop_drop,h]; rfl

variable (correct : ∀ (o : Item) (a : Slice Std.U8),
    replica.agrees o a = ok (decide (value o = some (raw a.val))))
include correct in
theorem votes (s : Slots) (a : Slice Std.U8) (xs : List Item) (i n : Index)
    (h : s.val.drop i.val = xs) (hn : n.val ≤ i.val) :
    ∃ k, replica.votes_loop s a n i = ok k ∧
      k.val = n.val + (xs.map value).count (some (raw a.val)) := by
  induction xs generalizing i n with
  | nil =>
    have sz := congrArg List.length h
    simp only [List.length_drop,List.length_nil] at sz
    have last : ¬i < s.len := not_lt.mpr (show s.val.length ≤ i.val by omega)
    unfold replica.votes_loop
    rw [loop]
    simp only [replica.votes_loop.body,last,ite_false,bind_ok]
    exact ⟨n,rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨lt,get,_,tail⟩ := cursor s i x xs h
    have small : i.val+1 < 2^UScalarTy.Usize.numBits :=
      lt_of_le_of_lt (show i.val+1 ≤ s.len.val from lt) s.len.hBounds
    obtain ⟨j,add,v⟩ := inc i small
    rw [← v] at tail
    unfold replica.votes_loop
    rw [loop]
    by_cases eq : value x = some (raw a.val)
    · obtain ⟨m,plus,w⟩ := inc n (by omega)
      obtain ⟨k,run,num⟩ := ih j m tail (by omega)
      have step : replica.votes_loop.body s a n i = ok (ControlFlow.cont (m,j)) := by
        simp only [replica.votes_loop.body,lt,ite_true,get,bind_ok,correct,eq,decide_true,plus,add]
      refine ⟨k,?_,?_⟩
      · simp only [step,bind_ok];exact run
      · simp [eq]; omega
    · obtain ⟨k,run,num⟩ := ih j n tail (by omega)
      have step : replica.votes_loop.body s a n i = ok (ControlFlow.cont (n,j)) := by
        simp only [replica.votes_loop.body,lt,ite_true,get,bind_ok,correct,eq,decide_false,Bool.false_eq_true,ite_false,add]
      refine ⟨k,?_,?_⟩
      · simp only [step,bind_ok];exact run
      · simp [eq]; omega

include correct in
theorem search (s : Slots) (w : Index) (hw : w.val = s.val.length)
    (xs : List Item) (i : Index) (h : s.val.drop i.val = xs) :
    ∃ out, replica.majority_loop s w i = ok out ∧
      lookup s out = Adaptive.TypedGraph.Replication.scan (s.val.map value) (xs.map value) := by
  induction xs generalizing i with
  | nil =>
    have sz := congrArg List.length h
    simp only [List.length_drop,List.length_nil] at sz
    have done : ¬i < w := not_lt.mpr (show w.val ≤ i.val by omega)
    unfold replica.majority_loop
    rw [loop]
    simp only [replica.majority_loop.body,done,ite_false,bind_ok]
    exact ⟨none,rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨lt,get,atI,tail⟩ := cursor s i x xs h
    have lt' : i < w := show i.val < w.val from hw.symm ▸ (show i.val < s.val.length from lt)
    obtain ⟨j,add,v⟩ := inc i (lt_of_le_of_lt (show i.val+1 ≤ s.len.val from lt) s.len.hBounds)
    rw [← v] at tail
    obtain ⟨out,run,res⟩ := ih j tail
    unfold replica.majority_loop
    rw [loop]
    cases x with
    | none =>
      have step : replica.majority_loop.body s w i = ok (ControlFlow.cont j) := by
        simp only [replica.majority_loop.body,lt',ite_true,get,bind_ok,add]
      refine ⟨out,?_,res⟩
      simp only [step,bind_ok];exact run
    | some x =>
      obtain ⟨k,vote,num⟩ := votes correct s (alloc.vec.Vec.deref x) s.val 0#usize 0#usize rfl le_rfl
      have dx : (alloc.vec.Vec.deref x).val = x.val := by simp [alloc.vec.Vec.deref]
      rw [dx] at num
      change k.val = 0 + _ at num
      have half : ∃ d : Index, w / 2#usize = ok d ∧ d.val=w.val/2 := by
        change ∃ d, UScalar.div w 2#usize = ok d ∧ _
        rw [UScalar.div,ite_eq_left_iff.mpr (fun h => False.elim (h (by decide)))]
        exact ⟨_,rfl,rfl⟩
      obtain ⟨d,div,dv⟩ := half
      change replica.votes _ _ = _ at vote
      by_cases win : k > d
      · have step : replica.majority_loop.body s w i = ok (ControlFlow.done (some i)) := by
          simp only [replica.majority_loop.body,lt',ite_true,get,bind_ok,vote,div,win]
        have high : (s.val.map value).length / 2 < (s.val.map value).count (some (raw x.val)) := by
          have : d.val < k.val := win
          rw [List.length_map]; omega
        refine ⟨some i,?_,?_⟩
        · simp only [step,bind_ok]
        · simp only [lookup,Option.bind_some,atI,List.map_cons,value,Option.map_some,Adaptive.TypedGraph.Replication.scan,high,ite_true]
      · have step : replica.majority_loop.body s w i = ok (ControlFlow.cont j) := by
          simp only [replica.majority_loop.body,lt',ite_true,get,bind_ok,vote,div,win,ite_false,add]
        have low : ¬(s.val.map value).length / 2 < (s.val.map value).count (some (raw x.val)) := by
          have : k.val ≤ d.val := le_of_not_gt win
          rw [List.length_map]; omega
        refine ⟨out,?_,?_⟩
        · simp only [step,bind_ok];exact run
        · simp only [List.map_cons,value,Option.map_some,Adaptive.TypedGraph.Replication.scan,low,ite_false];exact res

def width (five : Bool) : Index := if five then 5#usize else 3#usize
include correct in
theorem selection (s : Slots) (five : Bool) :
    ∃ out, replica.majority s five = ok out ∧
      lookup s out = (if s.val.length=(width five).val then Adaptive.TypedGraph.Replication.scan (s.val.map value) (s.val.map value) else none) := by
  have init : (if five then ok 5#usize else ok 3#usize) = ok (width five) := by cases five <;> rfl
  simp only [replica.majority,init,bind_ok,bne_iff_ne]
  by_cases he : s.len=width five
  · have w : (width five).val = s.val.length := by rw [← he];rfl
    simp only [he,ne_eq,not_true_eq_false,ite_false,w,ite_true]
    exact search correct s _ w s.val 0#usize rfl
  · have ne : s.val.length≠(width five).val := fun h => he (UScalar.eq_of_val_eq h)
    rw [ite_eq_left he,ite_eq_right ne]
    exact ⟨none,rfl,rfl⟩

open ReplicaAdapter
open Adaptive.TypedGraph
open scoped Classical
noncomputable section

theorem byteVote (o : Item) (a : Buf) :
    replica.agrees o a = ok (decide (value o = some (raw a.val))) := by
  cases o with
  | none => simp [replica.agrees,value]
  | some x =>
    let b := alloc.vec.Vec.deref x
    have dx : b.val = x.val := by simp [b,alloc.vec.Vec.deref]
    obtain ⟨k,run,eq⟩ := page a.val b.val a.len x.len rfl (by rw [dx];rfl)
    have m : replica.matched pairs ⟨a,b,false⟩ = ok k := (pairMatch _ _ false).trans run
    simp only [replica.agrees]
    rw [m,bind_ok,eq,dx]
    apply congrArg Result.ok
    apply Bool.eq_iff_iff.mpr
    simp [value,rawInj,eq_comm]

theorem exactSelect (s : Slots) (five : Bool) :
    ∃ out, replica.majority s five = ok out ∧
      lookup s out = Replication.select (width five).val (s.val.map value) := by
  obtain ⟨out,run,eq⟩ := selection byteVote s five
  exact ⟨out,run,by simpa only [Replication.select,List.length_map] using eq⟩

theorem noWinner (s : Slots) (five : Bool)
    (low : ∀ x : Payload, (s.val.map value).count (some x) ≤ (width five).val / 2) :
    ∃ out, replica.majority s five = ok out ∧ lookup s out = none := by
  obtain ⟨out,run,eq⟩ := exactSelect s five
  exact ⟨out,run,eq.trans (Replication.refuse low)⟩

variable {A : Type} {expected : A}
structure Concrete (g : Replication.Group A expected) where
  slots : Slots
  five : Bool
  values : slots.val.map value = g.slots
  size : (width five).val = 2*g.k+1

def read {g : Replication.Group A expected} (c : Concrete g) : Result (Option A) := do
  let idx ← replica.majority c.slots c.five
  ok ((lookup c.slots idx).bind g.decode)

theorem winner {g : Replication.Group A expected} (c : Concrete g) :
    ∃ out, replica.majority c.slots c.five = ok out ∧ lookup c.slots out = some g.envelope := by
  obtain ⟨out,run,eq⟩ := exactSelect c.slots c.five
  rw [c.values,c.size,Replication.majority g.width g.budget] at eq
  exact ⟨out,run,eq⟩

theorem readSpec {g : Replication.Group A expected} (c : Concrete g) :
    read c = ok (some expected) := by
  obtain ⟨out,run,eq⟩ := winner c
  simp only [read,run,bind_ok,eq,Option.bind_some,g.checked]

open ReplicationUnits (Data Votes Image Packed)
inductive Bodies : {es : List ReplicationUnits.Edit} → Votes es → Type where
  | nil : Bodies .nil
  | cons {e : ReplicationUnits.Edit} {es : List ReplicationUnits.Edit}
      {body : Replication.Group Data e.body} {rest : Votes es} :
      Concrete body → Bodies rest → Bodies (.cons body rest)

def collect {es} {v : Votes es} : Bodies v → Result (Option (List Data))
  | .nil => ok (some [])
  | .cons c rest => do
    let x ← read c
    let xs ← collect rest
    ok (x.bind fun b => xs.map (b :: ·))

theorem bodiesSpec {es} {v : Votes es} (bs : Bodies v) :
    collect bs = ok (some (es.map ReplicationUnits.Edit.body)) := by
  induction bs with
  | nil => rfl
  | cons c rest ih => simp [collect,readSpec,ih]

def load {s bytes} {img : Image s bytes} (manifest : Concrete img.manifest) (bs : Bodies img.bodies) :
    Result (Option Data) := do
  let hs ← read manifest
  let ps ← collect bs
  ok (hs.bind fun h => ps.map fun p => ReplicationUnits.rebuild s (List.zipWith ReplicationUnits.join h p))

theorem loadSpec {s bytes} {img : Image s bytes} (manifest : Concrete img.manifest) (bs : Bodies img.bodies) :
    load manifest bs = ok (some bytes) := by
  simp only [bind_ok,Option.bind_some,Option.map_some,load,readSpec,bodiesSpec,ReplicationUnits.combine,ReplicationUnits.roundtrip]

open PersistCollections RepeatedRecoveryCTL RecoveryCTL.Mode
open AdaptiveReplication
open Replication (chosen bundle)
open MigrationCTL (Side engine)
def readHead {s b} (n : Nat) (debris : List Nat) (g : Packed s b)
    (m : Concrete g.image.manifest) (bs : Bodies g.image.bodies) (rev : Nat) :
    Result (Option (Data × Version PersistCollections.State)) := do
  let bytes ← load m bs
  ok (do
    let rawBytes ← bytes
    let decoded ← g.decode rawBytes
    if decoded.generation = Replication.latest n debris then
      return (decoded.metadata,⟨rev,← MigrationCTL.decode decoded.media⟩)
    else none)

theorem readHeadSpec {s b} (n : Nat) (debris : List Nat) (g : Packed s b)
    (m : Concrete g.image.manifest) (bs : Bodies g.image.bodies) (rev : Nat) :
    readHead n debris g m bs rev = ok (ReplicationUnits.readHead n debris g rev) := by
  simp only [readHead,loadSpec,bind_ok,ReplicationUnits.readHead,ReplicationUnits.load_ok]

theorem recover {c q w p last}
    (h : History c q (w,p,running) last)
    (kept : Bool) (n : Nat) (debris : List Nat) (old : ∀ d ∈ debris, d ≤ n)
    (attrs : Side → Data) (ctx : Side → AdaptiveReplication.Context)
    (g : Packed (layout (ctx (chosen p kept)) (survivor c q (chosen p kept)))
      (bundle w n attrs (chosen p kept)))
    (m : Concrete g.image.manifest) (bs : Bodies g.image.bodies) :
    let side := chosen p kept
    let head := if Replication.visible p kept then n+1 else n
    let v := MigrationCTL.version w side
    readHead head debris g m bs v.number = ok (some (attrs side,v)) ∧
      v.value.Valid ∧ Above v last ∧ AG engine (w,p,recovered side) (guarantee engine last) := by
  intro side head v
  have r := adaptiveRecovery h kept n debris old attrs ctx g
  exact ⟨(readHeadSpec _ _ _ _ _ _).trans (congrArg Result.ok r.1),r.2.1,r.2.2.1,(restartSafety h kept).2⟩
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaVote
