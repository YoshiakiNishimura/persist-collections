import ReplicaAttempt
namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage
open Adaptive.TypedGraph
open ReplicationUnits (Edit Data literal header)
open Planner.Folding (source)
open scoped Classical
noncomputable section
open ReplicaAdapter ReplicaPipeline ReplicaName ReplicaNamespace

theorem otherName {s path old fresh a frame t r}
    (effect : AttemptEffect s path old fresh a frame t r)
    {k} (other : k ≠ path) : t.names k = s.names k := by
  unfold AttemptEffect at effect
  dsimp only at effect
  split at effect
  · rw [effect.1]; simp [attach]; split <;> simp [other]
  · split at effect
    · obtain ⟨_,_,_,_,_,_,eq,_⟩ := effect
      rw [eq]
      simp [storePrefix,other]
      unfold unbind attach
      split_ifs <;> simp [other]
    · rw [effect.1]
      unfold unbind attach
      split_ifs <;> simp [other]

structure SlotPlan where
  path : Nat → Nat
  old : Nat → Nat
  fresh : Nat → Nat
  trace : Nat → FileAttempt
  frame : Buffer

def SlotPlan.attempt (p : SlotPlan) (i : Nat) (s t : Staging) (r : Option ByteWrite.Bytes) :=
  AttemptEffect s (p.path i) (p.old i) (p.fresh i) (p.trace i) p.frame t r

inductive OrderedSlots (p : SlotPlan) : Nat → Nat → Staging → Staging → Status → Prop where
  | done {i s} : OrderedSlots p i 0 s s (.Ok ())
  | stop {i n s t} (effect : p.attempt i s t none)
      (failed : acceptedSlot (p.trace i) p.frame = false) :
      OrderedSlots p i (n+1) s t (.Err ())
  | more {i n s t u bytes code} (effect : p.attempt i s t (some bytes))
      (good : acceptedSlot (p.trace i) p.frame = true)
      (tail : OrderedSlots p (i+1) n t u code) :
      OrderedSlots p i (n+1) s u code

def SlotPlan.ready (p : SlotPlan) (live : Nat → Prop) (s : Staging) (i w : Nat) :=
  ∀ j, i ≤ j → j < w → s.names (p.path j) = none ∧ ¬ live (p.fresh j)

theorem orderedLoop {live initial} (p : SlotPlan) (w : Index)
    (unique : UniqueSlots w.val p.path) (n : Nat) (i : Index) (bound : w.val = i.val+n)
    {s} (before : PrivateRun live initial s) (ready : p.ready live s i.val w.val) :
    ∃ t code, replica.emit_slots_loop (unitSink p.trace p.frame) () w i = ok (code,()) ∧
      OrderedSlots p i.val n s t code ∧ PrivateRun live initial t := by
  induction n generalizing i s with
  | zero =>
    refine ⟨s,.Ok (),?_,.done,before⟩
    have ge : ¬ i < w := not_lt.mpr (show w.val ≤ i.val by omega)
    unfold replica.emit_slots_loop
    rw [loop]
    simp [replica.emit_slots_loop.body,ge]
  | succ n ih =>
    have lt : i < w := show i.val < w.val by omega
    obtain ⟨empty,fresh⟩ := ready i.val le_rfl (by omega)
    obtain ⟨t,r,effect,exec,after,_⟩ := privateUnit before (p.path i.val) (p.old i.val)
      (p.fresh i.val) p.trace i p.frame empty fresh
    have agree := unitSpec p.trace p.frame i
    rw [exec,Result.ok.injEq,Prod.mk.injEq] at agree
    unfold replica.emit_slots_loop
    rw [loop]
    cases r with
    | none =>
      have bad : acceptedSlot (p.trace i.val) p.frame = false := by
        cases h : acceptedSlot (p.trace i.val) p.frame <;> simp [h,status] at agree ⊢
      refine ⟨t,.Err (),?_,.stop effect bad,after⟩
      simp [replica.emit_slots_loop.body,lt,exec,status]
    | some bytes =>
      have good : acceptedSlot (p.trace i.val) p.frame = true := by
        cases h : acceptedSlot (p.trace i.val) p.frame <;> simp [h,status] at agree ⊢
      obtain ⟨j,incRun,eq⟩ := inc i (by have := w.hBounds; omega)
      have next : p.ready live t j.val w.val := by
        intro k lo hi
        have ne : p.path k ≠ p.path i.val := fun e =>
          by have := unique k i.val hi (by omega) e; omega
        rw [otherName effect ne]
        exact ready k (by omega) hi
      obtain ⟨u,code,run,tail,final⟩ := ih j (by omega) after next
      rw [eq] at tail
      refine ⟨u,code,?_,.more effect good tail,final⟩
      simp [replica.emit_slots_loop.body,lt,exec,status,incRun]
      exact run

theorem orderedSlots {live initial s} (p : SlotPlan) (five : Bool)
    (unique : UniqueSlots (width five).val p.path)
    (before : PrivateRun live initial s) (ready : p.ready live s 0 (width five).val) :
    ∃ t code, replica.emit_slots (unitSink p.trace p.frame) () five = ok (code,()) ∧
      OrderedSlots p 0 (width five).val s t code ∧ PrivateRun live initial t := by
  obtain ⟨t,code,exec,steps,after⟩ :=
    orderedLoop p (width five) unique (width five).val 0#usize (by simp) before ready
  refine ⟨t,code,?_,steps,after⟩
  cases five <;> simpa [replica.emit_slots,width] using exec

theorem firstSlotError {p i n s t code} (steps : OrderedSlots p i n s t code)
    (err : code = .Err ()) (unique : UniqueSlots (i+n) p.path) :
    ∃ k, i ≤ k ∧ k < i+n ∧ acceptedSlot (p.trace k) p.frame = false ∧
      (∀ j, i ≤ j → j < k → acceptedSlot (p.trace j) p.frame = true) ∧
      ∀ j, k < j → j < i+n → t.names (p.path j) = s.names (p.path j) := by
  induction steps with
  | done => contradiction
  | @stop i n s t effect failed =>
    refine ⟨i,le_rfl,by omega,failed,fun _ _ _ => by omega,?_⟩
    intro j lo hi
    exact otherName effect (fun eq => by have := unique j i hi (by omega) eq; omega)
  | @more i n s t u bytes code effect good tail ih =>
    obtain ⟨k,lo,hi,bad,pre,post⟩ := ih err (by rw [show i+1+n = i+(n+1) by omega]; exact unique)
    refine ⟨k,by omega,by omega,bad,?_,?_⟩
    · intro j left right
      by_cases eq : j = i
      · exact eq.symm ▸ good
      · exact pre j (by omega) right
    · intro j left right
      rw [post j left (by omega)]
      exact otherName effect (fun eq => by have := unique j i right (by omega) eq; omega)

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
