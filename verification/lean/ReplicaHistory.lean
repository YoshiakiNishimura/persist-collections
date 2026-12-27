import ReplicaFinal

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaStorage
open Aeneas Aeneas.Std Result ReplicaVote
open Planner.Folding (source)
open ReplicaAdapter ReplicaCost ReplicaPipeline
noncomputable section

/-- Model the caller's fallible conversion after the extracted u64 sum. -/
def toSize (x : Word) : Option Size :=
  if h : x.val < 2^UScalarTy.Usize.numBits then some (UScalar.ofNatCore x.val h)
  else none

def measured (bs : List Buffer) : Result (Option Size) := do
  let sum ← folding.sum source (bs.map (fun b => cap b.val.length))
  ok (sum.bind toSize)

theorem historyExact (bs : List Buffer) :
    measured bs = ok (if h : (joinedPages bs).length < 2^UScalarTy.Usize.numBits
      then some (UScalar.ofNatCore (joinedPages bs).length h) else none) := by
  have size : (bs.map (fun b => b.val.length)).sum = (joinedPages bs).length := by
    simp [joinedPages,List.length_flatten,Function.comp_def]
  rw [measured,historySum,bind_ok,size,Planner.Folding.checked]
  split
  next small =>
    simp only [Option.bind_some,toSize,Planner.Folding.checked_val _ small]
  next large =>
    have overflow : ¬ (joinedPages bs).length < 2^UScalarTy.Usize.numBits := by
      intro fits
      exact large (fits64 (UScalar.ofNatCore (joinedPages bs).length fits))
    rw [dite_eq_right overflow]; rfl

theorem measuredIff (bs : List Buffer) (n : Size) :
    measured bs = ok (some n) ↔ n.val = (joinedPages bs).length := by
  rw [historyExact]
  split
  · rw [Result.ok.injEq,Option.some.injEq]
    exact ⟨fun h => by rw [← h]; rfl,fun h => UScalar.eq_of_val_eq h.symm⟩
  next no =>
    have ne : n.val ≠ (joinedPages bs).length := fun h => no (h ▸ n.hBounds)
    simp [ne]

theorem measuredSum (bs : List Buffer) (n : Size) (run : measured bs = ok (some n)) :
    folding.sum source (bs.map (fun b => cap b.val.length)) = ok (some (cap n.val)) :=
  pageHistory bs n ((measuredIff bs n).mp run).symm

theorem measuredPage (bs : List Buffer) (total : Size)
    (size : (joinedPages bs).length = total.val) :
    measured bs = ok (some total) := (measuredIff bs total).mpr size.symm

open Adaptive.TypedGraph Adaptive.TypedGraph.AdaptiveReplication

theorem boundedReplay (r : Raw) (new : Buffer) (h : Header) (hs : List Header)
    (a : Inputs) (allow : Reserve) (head : Word)
    (count : Size) (size : count.val = (h::hs).length)
    (baseGate : replica.valid_base h.left h.right = ok true)
    (each : ∀ i (hi : i < (h::hs).length), ∃ b, sizedRead a head i (h::hs)[i] b)
    (diff : Bool) (checked : replica.replay_count count diff = ok true)
    (prev : Option (N × N)) (pending : Option Layout) (n : Nat) :
    ∃ base bs, loadAll (checkedRead head (readFrame a)) 0 (h::hs) = some (base::bs) ∧
    (base::bs).length = count.val ∧
    ∀ old total sum, replica.replay_edits source (adapter allow)
      ((hs.zip bs).map fun x => encode (attach x.1 x.2)) base h.origin head = ok (true,old) →
    finalCheck a.crc old total sum = ok true →
    (joinedPages (base::bs)).length < 2^UScalarTy.Usize.numBits →
    ∃ history : Size, measured (base::bs) = ok (some history) ∧
    let image := if diff then base.val else []
    let obs := input {r with history := cap history.val, depth := cap count.val}
      old.val new.val image (chunks old.val new.val) a.five prev
    old.val.length = total.val ∧ a.crc (raw old.val) = sum ∧
    (∀ seed, old.val = ((h::hs).zipWith attach (base::bs)).foldl splice seed) ∧
    (∀ k, (observed obs k).depth.val = count.val ∧
      (observed obs k).retained.val = (joinedPages (base::bs)).length) ∧
    planSafe obs (if diff then .differential else .log) pending a.five n := by
  obtain ⟨base,bs,load,size',plan⟩ := replayFinal r new h hs a allow head count size
    baseGate each diff checked prev pending n
  refine ⟨base,bs,load,size',?_⟩
  intro old total sum run gate bound
  let history : Size := UScalar.ofNatCore _ bound
  have measuredOk := measuredPage (base::bs) history rfl
  exact ⟨history,measuredOk,plan old total sum _ run gate (measuredSum _ _ measuredOk)⟩

/-- Successful replay count and load guarantee a nonempty block list
    before indexing the differential base. -/
theorem baseAvailable (hs : List Header) (count : Size) (diff : Bool)
    (size : count.val = hs.length) (valid : replica.replay_count count diff = ok true)
    (read : Nat → Header → Option Buffer) (bs : List Buffer)
    (load : loadAll read 0 hs = some bs) :
    ∃ b tail, bs = b::tail ∧ tail.length ≤ if diff then 1 else 32 := by
  obtain ⟨h,rest,rfl,bound⟩ := baseExists hs count diff size valid
  have len := (paired _ _ _ _ load).1
  cases bs with
  | nil => simp at len
  | cons b tail =>
    simp at len
    exact ⟨b,tail,rfl,len.symm ▸ bound⟩

theorem wholePlan (r : Raw) (old new : Buffer) (five : Bool)
    (prev : Option (N × N)) (pending : Option Layout) (n : Nat) :
    let obs := input {r with history := 0#u64, depth := 0#u64}
      old.val new.val [] (chunks old.val new.val) five prev
    (∀ k, (observed obs k).depth.val = 0 ∧ (observed obs k).retained.val = 0) ∧
    planSafe obs .whole pending five n := by
  refine ⟨fun _ => ⟨rfl,rfl⟩,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,space,_,plans⟩ := sliceEndToEnd
    {r with history := 0#u64, depth := 0#u64} old new (Slice.new Std.U8)
    five prev .whole pending n
  refine ⟨space,?_⟩
  rcases plans with no | ⟨q,wins,_,_,read,history⟩
  · exact Or.inl no
  · exact Or.inr ⟨q,wins,read,history⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaStorage
