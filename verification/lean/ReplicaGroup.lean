import ReplicaCommit

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage ReplicaName ReplicaNamespace
open scoped Classical
noncomputable section
open ByteWrite (Events)
open ReplicaAdapter ReplicaPipeline
open Adaptive.TypedGraph

def unpackWire (f : PairDigest) (pre bytes : Payload) : Option Payload :=
  let body := (bytes.drop pre.length).take (bytes.length - pre.length - 4)
  if bytes = wire f pre body then some body else none

theorem unpackOk (f : PairDigest) (pre body : Payload) :
    unpackWire f pre (wire f pre body) = some body := by
  have size : (wire f pre body).length - pre.length - 4 = body.length := by
    simp [wire,digestBytes]
  unfold unpackWire
  rw [size]
  simp [wire,List.append_assoc]

theorem unpackIff (f : PairDigest) (bytes pre out : Buffer) :
    replica.open_sealed pairAdapter f bytes pre = ok (some out) ↔
      unpackWire f (raw pre.val) (raw bytes.val) = some (raw out.val) := by
  rw [pairOpenIff]
  constructor
  · intro h; rw [h,unpackOk]
  · unfold unpackWire
    simp only
    split
    next h => intro eq; rw [← Option.some.inj eq]; exact h
    next => simp

variable {A : Type} {expected : A}
def dec (f : PairDigest) (pre : Payload) (inner : Payload → Option A) (bytes : Payload) :=
  (unpackWire f pre bytes).bind inner

theorem groupOfRows (f : PairDigest) (pre body : Buffer) (five : Bool)
    (len : Word) (rows : List ReplicaSize.Row) (k : Nat)
    (published : Published f pre body len rows k)
    (configured : rows.length = (width five).val) (budget : 2*k < rows.length)
    (inner : Payload → Option A) (checked : inner (raw body.val) = some expected) :
    ∃ (g : Replication.Group A expected) (c : Concrete g) (size : Size) (s : Slots),
      g.envelope = wire f (raw pre.val) (raw body.val) ∧
      g.decode = dec f (raw pre.val) inner ∧
      c.five = five ∧ len.val = size.val ∧ s.val = rows.map (ReplicaSize.gated len) ∧
      c.slots = exactSlots size s ∧ ReplicaVote.read c = ok (some expected) := by
  obtain ⟨size,sz,length⟩ := publishedSize published (by omega)
  have bound : rows.length ≤ Usize.max := by rw [configured]; scalar_tac
  let s := Slice.from (rows.map (ReplicaSize.gated len)) (by simpa using bound)
  have sv : s.val = rows.map (ReplicaSize.gated len) := by simp [s]
  let values := (exactSlots size s).val.map value
  have count := surviving published
  have widthEq : values.length = (width five).val := by
    simp [values,slotsVal,sv,configured]
  have odd : (width five).val = 2*((width five).val / 2)+1 := by cases five <;> decide
  let g : Replication.Group A expected := {
    k := (width five).val / 2
    slots := values
    envelope := wire f (raw pre.val) (raw body.val)
    decode := dec f (raw pre.val) inner
    width := widthEq.trans odd
    budget := by
      rw [widthEq]
      unfold values
      rw [slotsVal,exactCount,ite_eq_left length,sv]
      omega
    checked := by simp [dec,unpackOk,checked]
  }
  let c : Concrete g := ⟨exactSlots size s,five,rfl,odd⟩
  exact ⟨g,c,size,s,rfl,rfl,rfl,sz,sv,rfl,ReplicaVote.readSpec c⟩

theorem unpackTotal (f : PairDigest) (bytes pre : Buffer) :
    ∃ out, replica.open_sealed pairAdapter f bytes pre = ok out ∧
      out.map (fun b => raw b.val) = unpackWire f (raw pre.val) (raw bytes.val) := by
  obtain ⟨out,h⟩ := pairTotal f bytes pre
  refine ⟨out,h,?_⟩
  cases out with
  | some b => exact ((unpackIff _ _ _ _).mp h).symm
  | none =>
    cases d : unpackWire f (raw pre.val) (raw bytes.val) with
    | none => rfl
    | some p =>
      have fits : (p.map unpack).length ≤ Usize.max := by
        unfold unpackWire at d
        simp only at d
        split at d
        next =>
          rw [← Option.some.inj d,List.length_map,List.length_take,List.length_drop,raw,
            List.length_map]
          exact Nat.le_trans (by omega) bytes.property
        next => contradiction
      let b := Slice.from (p.map unpack) fits
      have eq : raw b.val = p := by
        simp [b,raw,List.map_map,Function.comp_def,unpack,UScalar.ofNatCore_val_eq]
      rw [← eq,← unpackIff,h,Result.ok.injEq] at d
      contradiction

theorem commitGroup (f : PairDigest) (pre body : Buffer) (five : Bool)
    (attempt : Nat → Attempt) (other : replica.Barrier → Bool)
    (result : replica.Outcome) (rows : List ReplicaSize.Row)
    (configured : rows.length = (width five).val)
    (visible : result ≠ .Rejected)
    (inner : Payload → Option A) (checked : inner (raw body.val) = some expected) :
    ∃ a, replica.seal_trailer pairAdapter f pre body = ok a ∧
      let trailer := Array.to_slice a
      replica.publish (barriers other (fun i => completed (attempt i) pre body trailer))
        () five = ok (result,()) →
      2 * faults (fun i => output (attempt i) pre body trailer) 0 rows < rows.length →
      ∃ (len : Word) (g : Replication.Group A expected) (c : Concrete g) (size : Size) (s : Slots),
        g.envelope = wire f (raw pre.val) (raw body.val) ∧
        g.decode = dec f (raw pre.val) inner ∧
        c.five = five ∧ len.val = size.val ∧ s.val = rows.map (ReplicaSize.gated len) ∧
        c.slots = exactSlots size s ∧ ReplicaVote.read c = ok (some expected) := by
  obtain ⟨a,enc,derive⟩ := commitRows f pre body five attempt other result rows configured visible
  refine ⟨a,enc,?_⟩
  intro trailer run budget
  obtain ⟨len,h⟩ := derive run (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) budget)
  exact ⟨len,groupOfRows f pre body five len rows _ h configured budget inner checked⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
