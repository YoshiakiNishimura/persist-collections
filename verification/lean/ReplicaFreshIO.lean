import ReplicaLinkRead
namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage
open Adaptive.TypedGraph
open ReplicationUnits (Edit Data literal header)
open Planner.Folding (source)
open scoped Classical
noncomputable section
open ReplicaAdapter ReplicaPipeline ReplicaName ReplicaNamespace

theorem freshOutside {p i n s t code} (steps : OrderedSlots p i n s t code)
    {k} (apart : ∀ j, i ≤ j → j < i+n → k ≠ p.fresh j) :
    t.bytes k = s.bytes k := by
  induction steps with
  | done => rfl
  | stop effect _ => exact effectOutside effect (apart _ le_rfl (by omega))
  | more effect _ _ ih =>
    exact (ih (fun j lo hi => apart j (by omega) (by omega))).trans
      (effectOutside effect (apart _ le_rfl (by omega)))

theorem freshStored {s path old fresh a frame t bytes}
    (effect : AttemptEffect s path old fresh a frame t (some bytes))
    (miss : reuseLink a frame ≠ true)
    {rest out} (run : writing.complete_loop ByteWrite.device (a.events,[]) frame =
      ok (true,rest,out)) :
    (t.bytes fresh).map (fun v => v.val) = some out := by
  simp only [AttemptEffect,ite_eq_right miss,run] at effect
  split at effect
  · obtain ⟨done,r,b,small,eq,_,stored,_⟩ := effect
    simp only [Result.ok.injEq,Prod.mk.injEq] at eq
    rw [stored,storePrefix]
    simp only [Function.update_self,Option.map_some]
    rw [alloc.vec.Vec.from_val,eq.2.2]
  · simp at effect

theorem freshFinal {p i n s t code} (steps : OrderedSlots p i n s t code)
    (success : code = .Ok ()) (unique : UniqueSlots (i+n) p.fresh)
    {j} (lo : i ≤ j) (hi : j < i+n) (miss : reuseLink (p.trace j) p.frame ≠ true)
    {rest out} (run : writing.complete_loop ByteWrite.device ((p.trace j).events,[]) p.frame =
      ok (true,rest,out)) :
    (t.bytes (p.fresh j)).map (fun v => v.val) = some out := by
  induction steps with
  | done => omega
  | stop => contradiction
  | @more i n s t u bytes code effect good tail ih =>
    by_cases same : j = i
    · subst j
      rw [freshOutside tail (fun k left right eq => by
        have := unique i k (by omega) (by omega) eq
        omega)]
      exact freshStored effect miss run
    · exact ih success (by rw [show i+1+n = i+(n+1) by omega]; exact unique)
        (by omega) (by omega)

def allocationPlan {five} (a : Allocation five) (paths : Nat → Nat)
    (trace : Nat → FileAttempt) (frame : Buffer) : SlotPlan :=
  ⟨paths,a.old,fun i => a.first+i,trace,frame⟩

theorem orderedIO {fs five paths trace frame s t} {a : Allocation five}
    (steps : OrderedSlots (allocationPlan a paths trace frame) 0 (width five).val s t (.Ok ()))
    (stored : Inodes.stored fs = t.bytes)
    (reads : ∀ i, i < (width five).val → (trace i).linked = true →
      boundedLoad (s.bytes (a.old i)) frame.len (trace i).loaded) :
    FileIO fs a trace frame := by
  intro i hi
  have above := a.above i hi
  constructor
  · intro link
    rw [stored,freshOutside steps (k := a.old i) (fun j _ _ => by
      change a.old i ≠ a.first+j
      omega)]
    exact reads i hi link
  · intro miss _ _ rest out run
    rw [stored]
    exact freshFinal steps rfl (fun _ _ _ _ => Nat.add_left_cancel)
      (j := i) (by omega) (by omega) miss run

theorem orderedAccepted {p i n s t code} (steps : OrderedSlots p i n s t code)
    (success : code = .Ok ()) {j} (lo : i ≤ j) (hi : j < i+n) :
    acceptedSlot (p.trace j) p.frame = true := by
  induction steps with
  | done => omega
  | stop => contradiction
  | @more i _ _ _ _ _ _ _ good _ ih =>
    by_cases eq : j = i
    · subst j; exact good
    · exact ih success (by omega) (by omega)

theorem orderedPlacement {fs five paths trace frame s t} {a : Allocation five}
    (steps : OrderedSlots (allocationPlan a paths trace frame) 0 (width five).val s t (.Ok ()))
    (stored : Inodes.stored fs = t.bytes)
    (reads : ∀ i, i < (width five).val → (trace i).linked = true →
      boundedLoad (s.bytes (a.old i)) frame.len (trace i).loaded)
    :
    LinkHistory five (a.names trace frame) ∧
    Placed fs trace frame 0 ((List.range (width five).val).map (a.names trace frame)) :=
  loadedPlacement a ((slotSuccess _ _ _).mpr (fun j hj => orderedAccepted steps rfl
    (j := j) (Nat.zero_le _) (by simpa using hj))) (orderedIO steps stored reads)

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
