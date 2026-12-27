import ReplicaStorage

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaStorage
open Aeneas Aeneas.Std Result

/-- Check a manifest using lengths alone, before constructing intermediate
    buffers. The suffix contributes its retained length to the next size. -/
def admissible (head : Word) : Nat → Word → List Patch → Prop
  | _,_,[] => True
  | size,i,p::ps =>
    let next := p.left.val + p.body.val.length + p.right.val
    i.val < p.origin.val ∧ p.origin.val ≤ head.val ∧
      p.left.val + p.right.val ≤ size ∧ next ≤ Usize.max ∧
      admissible head next p.origin ps

theorem construct (head : Word) (base : Buffer) (i : Word) (ps : List Patch)
    (okParts : admissible head base.val.length i ps) :
    ∃ old, Chain head base i ps old := by
  induction ps generalizing base i with
  | nil => exact ⟨base,.done _ _⟩
  | cons p ps ih =>
    obtain ⟨gt,le,within,fit,rest⟩ := okParts
    obtain ⟨result,run,missing,post⟩ := replay base.len p.left p.right i p.origin head
    cases result with
    | none => exact (missing.mp rfl ⟨gt,le,within⟩).elim
    | some e =>
      obtain ⟨eq,bound⟩ := post e rfl
      change e.val = base.val.length - p.right.val at eq
      let bytes := base.val.take p.left.val ++ p.body.val ++ base.val.drop e.val
      have len : bytes.length = p.left.val+p.body.val.length+p.right.val := by
        simp only [bytes,List.length_append,List.length_take,List.length_drop]
        omega
      let b : Buffer := Slice.from bytes (by rw [len]; exact fit)
      have value : b.val = bytes := by simp [b]
      have next : admissible head b.val.length p.origin ps := by rw [value,len];exact rest
      obtain ⟨old,chain⟩ := ih b p.origin next
      exact ⟨old,.step run value chain⟩

theorem validate {head base i ps old} (h : Chain head base i ps old) :
    admissible head base.val.length i ps := by
  induction h with
  | done => trivial
  | @step a b c i p ps e run bytes rest ih =>
    obtain ⟨out,eq,missing,post⟩ := replay a.len p.left p.right i p.origin head
    rw [run,Result.ok.injEq] at eq
    obtain ⟨gt,le,within⟩ := not_not.mp (mt missing.mpr (by rw [← eq]; simp))
    obtain ⟨ev,low⟩ := post e eq.symm
    change e.val = a.val.length-p.right.val at ev
    change p.left.val+p.right.val ≤ a.val.length at within
    have len : b.val.length = p.left.val+p.body.val.length+p.right.val := by
      rw [bytes]
      simp only [List.length_append,List.length_take,List.length_drop]
      omega
    refine ⟨gt,le,within,?_,?_⟩
    · rw [← len];simp
    · rw [← len];exact ih

theorem exactCriteria (head : Word) (base : Buffer) (i : Word) (ps : List Patch) :
    admissible head base.val.length i ps ↔
    ∃ old, Chain head base i ps old ∧ old.val = ps.foldl splice base.val := by
  constructor
  · intro h
    obtain ⟨old,chain⟩ := construct head base i ps h
    exact ⟨old,chain,replayExact chain⟩
  · rintro ⟨_,chain,_⟩; exact validate chain

open ReplicaAdapter ReplicaCost ReplicaPipeline
open Adaptive.TypedGraph Adaptive.TypedGraph.AdaptiveReplication
open PersistCollections RepeatedRecoveryCTL RecoveryCTL.Mode
open MigrationCTL (engine)
open Replication (chosen)
open Planner.Folding (source)
open scoped Classical
noncomputable section

theorem validatedPlan (r : Raw) (base new : Buf) (ps : List Patch)
    (prior head : Word) (ordered : prior.val ≤ head.val)
    (valid : admissible head base.val.length prior ps)
    (diff five : Bool) (length : ps.length ≤ if diff then 1 else 32)
    (prev : Option (N × N)) (pending : Option Layout) (n : Nat)
    (total : Word) (sum : folding.sum source ((retained base ps).map (fun x => cap x.val.length)) =
      ok (some total)) :
    ∃ old : Buf, let raw := {r with history := total, depth := cap (ps.length+1)}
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
  obtain ⟨old,chain⟩ := construct head base prior ps valid
  exact ⟨old,storedPlan r base old new ps prior head ordered chain diff five length prev pending n total sum⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaStorage
