import ReplicaProducer
namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage
open Adaptive.TypedGraph
open ReplicationUnits (Edit Data literal header)
open Planner.Folding (source)
open scoped Classical
noncomputable section
open Adaptive.TypedGraph.AdaptiveReplication
open PersistCollections RepeatedRecoveryCTL RecoveryCTL.Mode
open MigrationCTL (Side engine)
open Replication (chosen bundle)
open ReplicaName ReplicaNamespace ReplicaAdapter ReplicaPipeline

open MigrationCTL.Phase

theorem parsePerm {a b : List RawEntry} (p : a.Perm b) {xs : List ItemName}
    (h : a.mapM classifyRaw = some xs) :
    ∃ ys, b.mapM classifyRaw = some ys ∧ xs.Perm ys := by
  induction p generalizing xs with
  | nil => exact ⟨xs,h,.refl _⟩
  | cons x _ ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at h
    obtain ⟨u,hu,us,hus,rfl⟩ := h
    obtain ⟨vs,hvs,e⟩ := ih hus
    exact ⟨u::vs,by simp [List.mapM_cons,hu,hvs],e.cons _⟩
  | swap x y l =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at h
    obtain ⟨u,hu,v,hv,vs,hvs,rfl⟩ := h
    exact ⟨v::u::vs,by simp [List.mapM_cons,hu,hv,hvs],.swap _ _ _⟩
  | trans _ _ ih jh =>
    obtain ⟨ys,hy,e⟩ := ih h
    obtain ⟨zs,hz,f⟩ := jh hy
    exact ⟨zs,hz,e.trans f⟩

theorem publicPerm {xs ys : List ItemName} (p : xs.Perm ys) :
    (publicEntries xs).Perm (publicEntries ys) := by
  induction p with
  | nil => exact .nil
  | cons x _ ih => cases x <;> first | exact ih | exact ih.cons _
  | swap x y l => cases x <;> cases y <;> first | exact .refl _ | exact .swap _ _ _
  | trans _ _ ih jh => exact ih.trans jh

theorem winnerPerm {xs ys : List Gen} (p : xs.Perm ys) (nd : (xs.map Prod.fst).Nodup) :
    xs.foldl ReplicaStorage.choose none = ys.foldl ReplicaStorage.choose none := by
  have a : Maximal xs (xs.foldl ReplicaStorage.choose none) := maxScan xs [] none rfl
  have b : Maximal ys (ys.foldl ReplicaStorage.choose none) := maxScan ys [] none rfl
  cases hx : xs.foldl ReplicaStorage.choose none with
  | none =>
    rw [hx] at a
    change xs = [] at a
    rw [(a ▸ p.symm : ys.Perm []).eq_nil]; rfl
  | some x =>
    rw [hx] at a
    cases hy : ys.foldl ReplicaStorage.choose none with
    | none =>
      rw [hy] at b
      change ys = [] at b
      have := p.mem_iff.mp a.1
      simp [b] at this
    | some y =>
      rw [hy] at b
      have m := p.mem_iff.mpr b.1
      exact congrArg some (List.inj_on_of_nodup_map nd a.1 m (UScalar.eq_of_val_eq
        (Nat.le_antisymm (b.2 x (p.mem_iff.mp a.1)) (a.2 y m))))

theorem validPerm {xs ys : List Gen} (p : xs.Perm ys) :
    valid Prod.fst none [] xs ↔ valid Prod.fst none [] ys := by
  rw [validIff,validIff,(p.map Prod.fst).nodup_iff]
  simp only [p.mem_iff]

theorem streamPerm {a b : List RawEntry} (p : a.Perm b) :
    stream none [] none a = stream none [] none b := by
  rw [streamFold,streamFold]
  cases ha : a.mapM classifyRaw with
  | none =>
    cases hb : b.mapM classifyRaw with
    | none => rfl
    | some ys =>
      obtain ⟨xs,hx,_⟩ := parsePerm p.symm hb
      rw [ha] at hx
      contradiction
  | some xs =>
    obtain ⟨ys,hy,perm⟩ := parsePerm p ha
    rw [hy,Option.bind_some,Option.bind_some]
    have q := publicPerm perm
    by_cases h : valid Prod.fst none [] (publicEntries xs)
    · rw [ite_eq_left h,ite_eq_left ((validPerm q).mp h)]
      exact congrArg some (winnerPerm q ((validIff _ _ _ _).mp h).1)
    · rw [ite_eq_right h,ite_eq_right (mt (validPerm q).mpr h)]

theorem directoryPerm {a b : List RawEntry} (p : a.Perm b) :
    readDirectory a = readDirectory b := by
  rw [directoryResult,directoryResult,eventsStream,eventsStream,streamPerm p]

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
