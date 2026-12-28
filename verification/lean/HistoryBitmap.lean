import HistoryFront
namespace PersistCollectionsProofKernel.HistoryBitmap
open Aeneas Aeneas.Std Result
abbrev K := Std.U64
abbrev Byte := Std.U8

theorem rem8 (x : K) : ∃ y : K, x % 8#u64 = ok y ∧ y.val = x.val % 8 := by
  change ∃ y : K, UScalar.rem x 8#u64 = ok y ∧ _
  simp [UScalar.rem]
  rfl

def set (b : Byte) (i : Nat) : Byte := ⟨b.bv ||| BitVec.twoPow 8 i⟩
def has (b : Byte) (i : Nat) := b.bv.getLsbD i

theorem flag (b : Byte) (i : Nat) (hi : i < 8) :
    (⟨b.bv &&& BitVec.twoPow 8 i⟩ : Byte) = 0#u8 ↔ has b i = false := by
  rw [BitVec.and_twoPow]
  unfold has
  split
  next h =>
    simp only [h,Bool.true_eq_false,iff_false]
    intro eq
    have e := congrArg (fun x : Byte => has x i) eq
    change (BitVec.twoPow 8 i).getLsbD i = (0#8).getLsbD i at e
    rw [BitVec.getLsbD_twoPow] at e; simp [hi] at e
  next h => simp [h]; rfl

theorem mark (b : Byte) (i : K) (hi : i.val < 8) :
    history_gc.mark_byte b i = ok (set b i.val, !has b i.val) := by
  obtain ⟨j,call,v⟩ := rem8 i
  rw [Nat.mod_eq_of_lt hi] at v
  have shift : 1#u8 <<< j = ok (⟨BitVec.twoPow 8 i.val⟩ : Byte) := by
    change UScalar.shiftLeft 1#u8 j.val = _
    rw [UScalar.shiftLeft,v,ite_eq_left (show i.val < UScalarTy.U8.numBits from hi),BitVec.twoPow_eq]
    rfl
  simp only [history_gc.mark_byte,call,bind_ok,shift,lift]
  change ok (set b i.val,decide ((⟨b.bv &&& BitVec.twoPow 8 i.val⟩ : Byte) = 0#u8)) = _
  simp only [flag b i.val hi]; simp

theorem reads (b : Byte) (i j : Nat) (hi : i < 8) :
    has (set b i) j = (has b j || decide (i = j)) := by
  change (b.bv ||| BitVec.twoPow 8 i).getLsbD j = _
  rw [BitVec.getLsbD_or,BitVec.getLsbD_twoPow]
  simp [has,hi]

def byteAt (base g : K) := (g.val - base.val) / 8
def bitAt (base g : K) := (g.val - base.val) % 8

theorem bounded {base g high : K} {n : Nat} (h : g.val ≤ high.val)
    (dense : byteAt base high < n) :
    byteAt base g < byteAt base high + 1 ∧ byteAt base high + 1 ≤ n := by
  unfold byteAt at *
  omega

theorem collision {base x y : K} (a : base.val ≤ x.val) (b : base.val ≤ y.val) :
    byteAt base x = byteAt base y ∧ bitAt base x = bitAt base y ↔ x = y := by
  constructor
  · unfold byteAt bitAt
    intro h
    apply UScalar.eq_of_val_eq
    omega
  · rintro rfl; exact ⟨rfl,rfl⟩

abbrev Table := Nat → Byte
def seen (t : Table) (base g : K) := has (t (byteAt base g)) (bitAt base g)
def store (t : Table) (base g : K) (v : Byte) : Table :=
  fun j => if j = byteAt base g then v else t j

theorem update (t : Table) (base g x : K) (a : base.val ≤ g.val) (b : base.val ≤ x.val) :
    seen (store t base g (set (t (byteAt base g)) (bitAt base g))) base x =
      (seen t base x || decide (x = g)) := by
  unfold seen store
  by_cases same : byteAt base x = byteAt base g
  · rw [ite_eq_left same,reads _ (bitAt base g) _ (Nat.mod_lt _ (by decide))]
    have bit : bitAt base g = bitAt base x ↔ x = g := by
      rw [← collision b a]; simp [same,eq_comm]
    simp only [same,bit]
  · have ne : x ≠ g := fun eq => same (by rw [eq])
    simp [same,ne]

open Maintenance.Allocator.Mutation.Recursive.HistoryGc (difference_spec)
open Maintenance.Allocator.Mutation.Recursive.ReplicaCost (cap)
open Maintenance.Allocator.Mutation.Recursive.Planner (bound)
theorem position (base g : K) :
    ∃ j k : K, history_gc.bitmap_position base g = ok (j,k) ∧
        j.val = byteAt base g ∧ k.val = bitAt base g := by
  let off := cap (g.val - base.val)
  have val : off.val = g.val - base.val := by
    simp only [off,cap,UScalar.ofNatCore_val_eq]
    exact min_eq_right (le_trans (Nat.sub_le _ _) (bound g))
  obtain ⟨j,d,dv⟩ := UScalar.div_spec off (y := 8#u64) (by simp)
  obtain ⟨k,m,mv⟩ := rem8 off
  change j.val = off.val / 8 at dv
  refine ⟨j,k,?_,by rw [dv,val]; rfl,by rw [mv,val]; rfl⟩
  rw [history_gc.bitmap_position,difference_spec,bind_ok,d,bind_ok,m,bind_ok]

def probe (t : Table) (base g : K) : Result (Table × Bool) := do
  let p ← history_gc.bitmap_position base g
  let r ← history_gc.mark_byte (t p.1.val) p.2
  ok ((fun j => if j = p.1.val then r.1 else t j), r.2)

theorem probe_spec (t : Table) (base g : K) :
    probe t base g = ok (store t base g (set (t (byteAt base g)) (bitAt base g)), !seen t base g) := by
  obtain ⟨j,k,pos,d,e⟩ := position base g
  have h : k.val < 8 := by rw [e]; exact Nat.mod_lt _ (by decide)
  simp only [probe,pos,bind_ok,mark _ k h,e,d,seen]; rfl

def Represents (base : K) (xs : List K) (t : Table) :=
  ∀ x : K, base.val ≤ x.val → (seen t base x = true ↔ x ∈ xs)

theorem empty (base : K) : Represents base [] (fun _ => 0#u8) := by
  intro x _
  change (0#8).getLsbD (bitAt base x) = true ↔ _
  simp

theorem exact_probe {base g : K} {xs : List K} {t : Table}
    (rep : Represents base xs t) (a : base.val ≤ g.val) :
    ∃ u, probe t base g = ok (u,decide (g ∉ xs)) ∧ Represents base (g::xs) u := by
  rw [probe_spec]
  refine ⟨store t base g (set (t (byteAt base g)) (bitAt base g)),?_,?_⟩
  · simp [← rep g a]
  · intro x b
    rw [update t base g x a b]
    simp [rep x b,List.mem_cons,or_comm]

def scan (base : K) (t : Table) : List K → Result Bool
  | [] => ok true
  | g :: gs => do
    let r ← probe t base g
    if r.2 then scan base r.1 gs else ok false

theorem scan_spec {base : K} (gs : List K) (lo : ∀ g ∈ gs, base.val ≤ g.val)
    {xs : List K} {t : Table} (rep : Represents base xs t) (nd : xs.Nodup) :
    scan base t gs = ok (decide (gs.reverse ++ xs).Nodup) := by
  induction gs generalizing xs t with
  | nil => simp [scan,nd]
  | cons g gs ih =>
    obtain ⟨u,call,next⟩ := exact_probe rep (lo g (by simp))
    by_cases h : g ∈ xs
    · have bad : ¬ (gs.reverse ++ g :: xs).Nodup := by
        intro e
        exact (List.nodup_cons.mp (List.nodup_append.mp e).2.1).1 h
      simp [scan,call,h,bad]
    · have recEq := ih (fun x hx => lo x (by simp [hx])) next (by simp [h,nd])
      simp [scan,call,h,recEq]

def span (s : K × K) (g : K) : K × K :=
  (if g.val < s.1.val then g else s.1, if s.2.val < g.val then g else s.2)

theorem extrema (gs : List K) (s : K × K) :
    let r := gs.foldl span s
    r.1.val ≤ s.1.val ∧ s.2.val ≤ r.2.val ∧
      ∀ g ∈ gs, r.1.val ≤ g.val ∧ g.val ≤ r.2.val := by
  induction gs generalizing s with
  | nil => simp
  | cons g gs ih =>
    simp only [List.foldl_cons,List.mem_cons]
    obtain ⟨l,h,rest⟩ := ih (span s g)
    have step : (span s g).1.val ≤ s.1.val ∧ s.2.val ≤ (span s g).2.val ∧
        (span s g).1.val ≤ g.val ∧ g.val ≤ (span s g).2.val := by
      unfold span; split_ifs <;> simp only <;> omega
    refine ⟨l.trans step.1,step.2.1.trans h,?_⟩
    intro x hx
    rcases hx with rfl | mem
    · exact ⟨l.trans step.2.2.1,step.2.2.2.trans h⟩
    · exact rest x mem

theorem dense_scan (gs : List K) (s : K × K) :
    let r := gs.foldl span s
    let last := byteAt r.1 r.2
    last < gs.length →
      gs ≠ [] ∧ last + 1 ≤ gs.length ∧
      (∀ g ∈ gs, byteAt r.1 g < last + 1) ∧
      scan r.1 (fun _ => 0#u8) gs = ok (decide gs.Nodup) := by
  intro r last dense
  have bounds := (extrema gs s).2.2
  refine ⟨by intro e; simp [e] at dense, dense, fun g hg => (bounded (bounds g hg).2 dense).1,?_⟩
  simpa using scan_spec gs (fun g hg => (bounds g hg).1) (empty r.1) (by simp)

end PersistCollectionsProofKernel.HistoryBitmap
