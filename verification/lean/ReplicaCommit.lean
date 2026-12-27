import ReplicaPublished

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage ReplicaName ReplicaNamespace
open scoped Classical
noncomputable section
open ByteWrite (Events)
open ReplicaAdapter ReplicaPipeline

structure Attempt where
  create : Bool
  sync : Bool
  events : Events

def completed (a : Attempt) (pre body trailer : Buffer) :=
  (slotSpec a.create a.sync a.events pre body trailer).choose

def output (a : Attempt) (pre body trailer : Buffer) :=
  (slotSpec a.create a.sync a.events pre body trailer).choose_spec.choose_spec.choose

def barriers (other : replica.Barrier → Bool) (good : Nat → Bool) :
    replica.Publication Unit where
  run _ op := ok ((match op with
    | .Slot i => good i.val
    | _ => other op), ())

theorem allSlots (five : Bool) (other : replica.Barrier → Bool) (good : Nat → Bool)
    (result : replica.Outcome) (run : replica.publish (barriers other good) () five = ok (result,()))
    (visible : result ≠ .Rejected) :
    ∀ i : Nat, i < (width five).val → good i = true := by
  cases five <;> simp [replica.publish,barriers,width] at run ⊢
  all_goals
    split_ifs at run <;> simp_all
    all_goals intro i hi; rcases i with _|_|_|_|_|i <;> first | assumption | omega

theorem completedSpec (a : Attempt) (pre body trailer : Buffer) :
    ∃ rest, replica.stage_slot (slot a.create a.sync) (a.events,[]) pre body trailer =
      ok (completed a pre body trailer,rest,output a pre body trailer) ∧
      (completed a pre body trailer = true → a.create = true ∧ a.sync = true) := by
  let h := slotSpec a.create a.sync a.events pre body trailer
  obtain ⟨run,post⟩ := h.choose_spec.choose_spec.choose_spec
  refine ⟨_,run,fun done => ?_⟩
  change h.choose = true at done
  rw [ite_eq_left done] at post
  exact ⟨post.1,post.2.1⟩

def intact (out : List Std.U8) (row : ReplicaSize.Row) : Prop :=
  ∃ v : alloc.vec.Vec Std.U8, row.2 = some v ∧ v.val = out ∧
    ∃ n : Word, row.1 = some n ∧ n.val = out.length

def faults (out : Nat → List Std.U8) : Nat → List ReplicaSize.Row → Nat
  | _, [] => 0
  | i, r::rs => faults out (i+1) rs + if intact (out i) r then 0 else 1

theorem damagedRows (f : PairDigest) (pre body : Buffer) (out : Nat → List Std.U8)
    (len : Word) (length : len.val = (wire f (raw pre.val) (raw body.val)).length)
    (rows : List ReplicaSize.Row) (i : Nat)
    (done : ∀ j, i ≤ j → j < i + rows.length → Staged f pre body (out j)) :
    Published f pre body len rows (faults out i rows) := by
  induction rows generalizing i with
  | nil => exact .nil
  | cons r rs ih =>
    simp only [List.length_cons] at done
    have head := done i le_rfl (by omega)
    have tail := ih (i+1) (fun j lo hi => done j (by omega) (by omega))
    rw [faults]
    split
    next h =>
      obtain ⟨v,hv,eq,n,hn,sz⟩ := h
      rw [← stagedWire head,raw,List.length_map] at length
      have same : n = len := by scalar_tac
      rw [same] at hn
      have hr : r = (some len,some v) := Prod.ext hn hv
      rw [hr]
      exact .intact v (eq.symm ▸ head) (by rw [eq,length]) tail
    next => exact .damaged r tail

theorem survivorLength (out : Nat → List Std.U8) (rows : List ReplicaSize.Row) (i : Nat)
    (budget : faults out i rows < rows.length) :
    ∃ j, i ≤ j ∧ j < i + rows.length ∧ ∃ len : Word, len.val = (out j).length := by
  induction rows generalizing i with
  | nil => simp at budget
  | cons r rs ih =>
    simp only [faults,List.length_cons] at budget ⊢
    split at budget
    next h =>
      obtain ⟨_,_,_,n,_,sz⟩ := h
      exact ⟨i,le_rfl,by omega,n,sz⟩
    next =>
      obtain ⟨j,lo,hi,len⟩ := ih (i+1) (by omega)
      exact ⟨j,by omega,by omega,len⟩

theorem commitRows (f : PairDigest) (pre body : Buffer) (five : Bool)
    (attempt : Nat → Attempt) (other : replica.Barrier → Bool)
    (result : replica.Outcome) (rows : List ReplicaSize.Row)
    (configured : rows.length = (width five).val)
    (visible : result ≠ .Rejected) :
    ∃ a, replica.seal_trailer pairAdapter f pre body = ok a ∧
      let trailer := Array.to_slice a
      let writes := fun i => output (attempt i) pre body trailer
      let k := faults writes 0 rows
      replica.publish (barriers other (fun i => completed (attempt i) pre body trailer))
        () five = ok (result,()) →
      k < rows.length → ∃ len, Published f pre body len rows k := by
  obtain ⟨a,tr,_⟩ := trailerSpec (f (raw pre.val) (raw body.val))
  have encoded : replica.seal_trailer pairAdapter f pre body = ok a := by
    simp only [replica.seal_trailer,pairAdapter,bind_ok,tr]
  refine ⟨a,encoded,?_⟩
  intro trailer writes k run budget
  have done : ∀ i, i < rows.length → Staged f pre body (writes i) := by
    intro i hi
    rw [configured] at hi
    have success := allSlots five other _ result run visible i hi
    obtain ⟨rest,exec,flags⟩ := completedSpec (attempt i) pre body trailer
    obtain ⟨create,sync⟩ := flags success
    rw [create,sync,success] at exec
    exact ⟨a,(attempt i).events,rest,encoded,exec⟩
  obtain ⟨j,_,hi,len,sz⟩ := survivorLength writes rows 0 budget
  simp only [Nat.zero_add] at hi
  refine ⟨len,damagedRows f pre body writes len ?_ rows 0 (fun i _ h => done i (by omega))⟩
  rw [← stagedWire (done j hi),raw,List.length_map,sz]

theorem commitVote {n : Nat} {xs : List Gen} (live : Live n xs)
    (g : Gen) (hg : g ∈ xs) (f : PairDigest) (pre body : Buffer)
    (named : raw pre.val = name g) (attempt : Nat → Attempt)
    (other : replica.Barrier → Bool) (result : replica.Outcome)
    (rows : List ReplicaSize.Row) (configured : rows.length = (width g.2.1).val)
    (visible : result ≠ .Rejected) :
    ∃ a, replica.seal_trailer pairAdapter f pre body = ok a ∧
      let trailer := Array.to_slice a
      replica.publish (barriers other (fun i => completed (attempt i) pre body trailer))
        () g.2.1 = ok (result,()) →
      2 * faults (fun i => output (attempt i) pre body trailer) 0 rows < rows.length →
      ∃ (len : Word) (sizes : ReplicaSize.Slots) (slots : Slots) (expected : Size),
        sizes.val = rows.map Prod.fst ∧ slots.val = rows.map (ReplicaSize.gated len) ∧
        len.val = expected.val ∧ replica.majority_size sizes g.2.1 = ok (some len) ∧
        let s := exactSlots expected slots
        ∃ idx bytes out, replica.majority s g.2.1 = ok idx ∧ picked s idx = some bytes ∧
          replica.open_sealed pairAdapter f bytes pre = ok (some out) ∧ raw out.val = raw body.val := by
  obtain ⟨a,enc,derive⟩ := commitRows f pre body g.2.1 attempt other result rows configured visible
  refine ⟨a,enc,?_⟩
  intro trailer run budget
  obtain ⟨len,h⟩ := derive run (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) budget)
  exact ⟨len,publishedVote live g hg f pre body named len rows _ h configured budget⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
