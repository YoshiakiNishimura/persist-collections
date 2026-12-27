import ReplicaString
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
open MigrationCTL.Phase

def fillCells (n : Std.U64) (written : List Std.U8) :
    List Std.U8 → Result (Std.U64 × List Std.U8)
  | [] => ok (n,written)
  | _::cells => do
    let (q,d) ← replica.generation_digit n
    fillCells q (written ++ [d]) cells

theorem fillSpec (cells written : List Std.U8) (n : Std.U64) :
    ∃ q ds, fillCells n written cells = ok (q,written ++ ds) ∧
      emitDigits cells.length n = ok ds ∧ ds.length = cells.length ∧
      q.val = n.val / 10^cells.length := by
  induction cells generalizing written n with
  | nil => exact ⟨n,[],by simp [fillCells],rfl,rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨⟨r,d⟩,e,hr,_⟩ := stepExists n
    obtain ⟨q,ds,eq,es,len,hq⟩ := ih (written ++ [d]) r
    refine ⟨q,d::ds,?_,?_,by simp [len],?_⟩
    · simp [fillCells,e]
      simpa using eq
    · simp [emitDigits,e,es]
    · rw [hq,show r.val = _ from hr,Nat.div_div_eq_div_mul,List.length_cons,pow_succ']

def cursorString (g : Gen) : Result String := do
  let (_,ds) ← fillCells g.1 [] (List.replicate 20 0#u8)
  ok (assembleName g ds)

theorem fullWidth (n : Std.U64) (cells : List Std.U8) (size : cells.length = 20) :
    ∃ ds, fillCells n [] cells = ok (0#u64,ds) ∧
      emitDigits 20 n = ok ds ∧ ds.length = 20 := by
  obtain ⟨q,ds,e,es,len,hq⟩ := fillSpec cells [] n
  rw [size] at es len hq
  have small : n.val < 10^20 := by
    have bound := n.hBounds
    change n.val < 2^64 at bound
    omega
  have zero : q = 0#u64 := by
    apply UScalar.eq_of_val_eq
    rw [hq,Nat.div_eq_of_lt small]
    rfl
  exact ⟨ds,by simpa [zero] using e,es,len⟩

theorem cursorStringEq (g : Gen) : cursorString g = generationString g := by
  obtain ⟨ds,e,es,_⟩ := fullWidth g.1 (List.replicate 20 0#u8) (by simp)
  unfold cursorString generationString
  rw [e,es]
  simp

theorem cursorStrict (g : Gen) (nz : g.1.val ≠ 0) :
    ∃ s, cursorString g = ok s ∧ strictName s.toByteArray.data.toList = some g := by
  obtain ⟨s,e,_,h⟩ := stringRoundTrip g nz
  exact ⟨s,(cursorStringEq g).trans e,h⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
