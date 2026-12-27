import ReplicaBlocks
namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage
open Adaptive.TypedGraph
open ReplicationUnits (Edit Data literal header)
open Planner.Folding (source)
open scoped Classical
noncomputable section
open ReplicaAdapter ReplicaPipeline ReplicaName ReplicaNamespace

def Target.id : Target → Nat
  | .linked k | .created k => k

theorem attemptTarget {s path old fresh a frame t bytes}
    (effect : AttemptEffect s path old fresh a frame t (some bytes)) :
    (t.names path).map Target.id = some (if reuseLink a frame then old else fresh) := by
  simp only [AttemptEffect] at effect
  split at effect
  next hit =>
    rw [effect.1,ite_eq_left hit]
    have link := (Bool.and_eq_true_iff.mp hit).1
    simp [attach,link,Target.id]
  next miss =>
    rw [ite_eq_right miss]
    split at effect
    · obtain ⟨_,_,_,_,_,_,eq,_⟩ := effect
      simp [eq,storePrefix,Target.id]
    · simp at effect

theorem untouchedNames {p i n s t code} (steps : OrderedSlots p i n s t code)
    {k} (apart : ∀ j, i ≤ j → j < i+n → k ≠ p.path j) :
    t.names k = s.names k := by
  induction steps with
  | done => rfl
  | stop effect _ => exact otherName effect (apart _ le_rfl (by omega))
  | more effect _ _ ih =>
    exact (ih (fun j lo hi => apart j (by omega) (by omega))).trans
      (otherName effect (apart _ le_rfl (by omega)))

theorem slotTarget {p i n s t code} (steps : OrderedSlots p i n s t code)
    (success : code = .Ok ()) (unique : UniqueSlots (i+n) p.path)
    {j} (lo : i ≤ j) (hi : j < i+n) :
    (t.names (p.path j)).map Target.id = some (pickId p.old p.fresh p.trace p.frame j) := by
  induction steps with
  | done => omega
  | stop => contradiction
  | @more i n s t u bytes code effect good tail ih =>
    by_cases same : j = i
    · subst j
      rw [untouchedNames tail (fun k left right eq => by
        have := unique i k (by omega) (by omega) eq
        omega)]
      exact attemptTarget effect
    · exact ih success (by rw [show i+1+n = i+(n+1) by omega]; exact unique)
        (by omega) (by omega)

variable {live : Nat → Prop} {d : Storage}

def resolveParts (fs : Inodes) (b : Blocks live d.five) (u : Staging) (n : Nat) :=
  (List.range (width d.five).val).map fun j =>
    (u.names (b.name n j)).bind fun target => fs.observed target.id

theorem blockTarget {b : Blocks live d.five} {fresh p os n xs s t u frame}
    (one : OrderedSlots (b.toPartPaths.plan d n frame) 0 (width d.five).val s t (.Ok ()))
    (rest : PartSteps b.toPartPaths d fresh p os (n+1) xs t u)
    (j : Nat) (hj : j < (width d.five).val) :
    (u.names (b.name n j)).map Target.id = some ((b.alloc n).names (d.attempts n) frame j) := by
  rw [(blockFrame rest).2 n (by omega) j]
  have hit := slotTarget one rfl (fun k l _ _ h => (b.injective n k n l h).2)
    (j := j) (by omega) (by omega)
  simpa only [PartPaths.plan,b.offsets,Blocks.alloc,Allocation.names] using hit

theorem resolveBlock {b : Blocks live d.five} {fresh p os n xs s t u frame}
    (one : OrderedSlots (b.toPartPaths.plan d n frame) 0 (width d.five).val s t (.Ok ()))
    (rest : PartSteps b.toPartPaths d fresh p os (n+1) xs t u) (fs : Inodes) :
    resolveParts (d := d) fs b u n =
      ((List.range (width d.five).val).map ((b.alloc n).names (d.attempts n) frame)).map fs.observed := by
  rw [resolveParts,List.map_map]
  apply List.map_congr_left
  intro j hj
  have hit := blockTarget one rest j (List.mem_range.mp hj)
  cases h : u.names (b.name n j) <;> simp [h] at hit ⊢
  rw [hit]

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
