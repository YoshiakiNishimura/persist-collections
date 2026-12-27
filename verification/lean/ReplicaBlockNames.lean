import ReplicaFolderIO
import ReplicaAssembly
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

open ReplicaDecimal
namespace HeldRoot

variable {live : Nat → Prop} {fs : Inodes} {d : Storage}

def slotId (names : Children) (path : Nat → Nat → Nat) (i j : Nat) :=
  ((names (path i j)).map Target.id).getD 0

def blockRow (five : Bool) (names : Children) (path : Nat → Nat → Nat) (i : Nat) :=
  (List.range (width five).val).map (slotId names path i)

theorem installedByName {b : Blocks live d.five} {fresh p os n xs s u initial}
    (l : LocalPlacement fs d)
    (steps : PartSteps b.toPartPaths d fresh p os n xs s u)
    (stored : fs.stored = u.bytes)
    (stable : ∀ k, k < b.floor → s.bytes k = initial k)
    (reads : InitialReads (d := d) b initial fresh p os n xs)
    (rows : ∀ i, n ≤ i → i < n + xs.length →
      l.ids i = blockRow d.five u.names b.name i) :
    installedFrames l n (originsAt fresh p os n xs) (xs.map toEdit) ∧
    ∀ i, n ≤ i → i < n + xs.length → ∀ j, j < (width d.five).val →
      (u.names (b.name i j)).map Target.id = some (inodeAt l i j) := by
  induction steps with
  | nil => exact ⟨trivial,fun i lo hi => by simp at hi; omega⟩
  | @cons n x xs s t u hn hx one rest ih =>
    rw [InitialReads] at reads
    simp only [List.length_cons] at rows ⊢
    have next : ∀ k, k < b.floor → t.bytes k = initial k := by
      intro k hk
      rw [freshOutside one (k := k) (fun j _ _ => by
        change k ≠ b.fresh n j
        rw [b.offsets]
        change k ≠ b.floor + 5*n + j
        omega)]
      exact stable k hk
    obtain ⟨tail,bindings⟩ := ih stored next reads.2 (fun i lo hi => rows i (by omega) (by omega))
    obtain ⟨_,placed,_⟩ := blockPlacement one rest stored (by
      intro j hj linked
      rw [stable _ (b.below n j hj)]
      exact reads.1 hn hx j hj linked)
    let ids := (b.alloc n).names (d.attempts n) (partFrame fresh p os n x hn hx)
    have row : l.ids n = (List.range (width d.five).val).map ids := by
      rw [rows n le_rfl (by omega)]
      apply List.map_congr_left
      intro j hj
      unfold slotId
      rw [blockTarget one rest j (List.mem_range.mp hj)]
      rfl
    rw [originsAt,List.map_cons,installedFrames]
    refine ⟨⟨?_,tail⟩,?_⟩
    · intro i hi fit
      have eq : i = UScalar.ofNatCore n hn := UScalar.eq_of_val_eq hi
      subst i
      apply ofPlaced
      rw [row]
      exact placed
    · intro i lo hi j hj
      by_cases eq : i = n
      · subst i
        rw [blockTarget one rest j hj]
        simp [inodeAt,row,hj,ids]
      · exact bindings i (by omega) (by omega) j hj

theorem deriveBindings {b : Blocks live d.five} {fresh p os xs s u}
    (steps : PartSteps b.toPartPaths d fresh p os 0 xs s u)
    (stored : fs.stored = u.bytes)
    (reads : InitialReads (d := d) b s.bytes fresh p os 0 xs)
    (nonempty : 0 < xs.length)
    (budget : ∀ i, i < xs.length →
      2 * ((blockRow d.five u.names b.name i).map fs.mark).count true < (width d.five).val)
    {folder : Folder} (names : u.names = folder.parts) :
    ∃ l : LocalPlacement fs d,
      installedFrames l 0 (originsAt fresh p os 0 xs) (xs.map toEdit) ∧
      resolvesHealthy folder b.name l xs.length ∧
      ∀ i, i < xs.length → l.ids i = blockRow d.five folder.parts b.name i := by
  let l : LocalPlacement fs d := {
    ids := fun i => blockRow d.five u.names b.name (if i < xs.length then i else 0)
    size := by intro i; simp [blockRow]
    bound := by intro i; apply budget; split <;> assumption }
  have rows : ∀ i, i < xs.length → l.ids i = blockRow d.five u.names b.name i :=
    fun i hi => by simp [l,hi]
  obtain ⟨installed,bindings⟩ := installedByName l steps stored (fun _ _ => rfl) reads
    (fun i _ hi => rows i (by simpa using hi))
  refine ⟨l,installed,?_,by rw [← names]; exact rows⟩
  intro i hi j hj _
  rw [← names]
  exact Option.map_eq_some_iff.mp (bindings i (Nat.zero_le _) (by simpa using hi) j hj)

end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
