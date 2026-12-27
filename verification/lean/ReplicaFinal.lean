import ReplicaPages

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaStorage
open Aeneas Aeneas.Std Result ReplicaVote
open Planner.Folding (source)
open ReplicaAdapter ReplicaCost ReplicaPipeline
open Adaptive.TypedGraph Adaptive.TypedGraph.AdaptiveReplication
open PersistCollections RepeatedRecoveryCTL RecoveryCTL.Mode
open MigrationCTL (engine)
open Replication (chosen)
noncomputable section

/-- The CRC implementation is a parameter. No injectivity is needed. -/
def finalCheck (crc : Checksum) (image : Buffer) (total : Size) (sum : UInt32) :
    Result Bool := do
  let valid ← replica.final_len image.len total
  if valid then ok (decide (crc (raw image.val) = sum)) else ok false

theorem finalCheckSpec (crc : Checksum) (image : Buffer) (total : Size) (sum : UInt32) :
    finalCheck crc image total sum = ok true ↔
    image.val.length = total.val ∧ crc (raw image.val) = sum := by
  simp only [finalCheck,replica.final_len,bind_ok]
  split
  next eq =>
    have val := congrArg (fun x : Size => x.val) (of_decide_eq_true eq)
    change image.val.length = total.val at val
    simp [val]
  next ne =>
    have diff : image.val.length ≠ total.val := fun h =>
      ne (decide_eq_true (UScalar.eq_of_val_eq h))
    simp [diff]

def joinedPages (bs : List Buffer) := (bs.map (fun b => b.val)).flatten

theorem pageHistory (bs : List Buffer) (total : Size)
    (size : (joinedPages bs).length = total.val) :
    folding.sum source (bs.map (fun x => cap x.val.length)) = ok (some (cap total.val)) := by
  rw [historySum]
  simp only [joinedPages,List.length_flatten,List.map_map,Function.comp_def] at size
  rw [size,Planner.Folding.checked,ite_eq_left (fits64 total)]
  rfl

def planSafe (obs : Raw) (active : Layout) (pending : Option Layout) (five : Bool) (n : Nat) :=
  let c : Control := ⟨active,pending⟩
  ∃ space, let t := roundMarket active obs space
    ((∀ y, ¬fits t y) ∧ ∀ result, execute active obs pending result = ok (c,false)) ∨
    (∃ q : Forecast, (∀ y, fits t y → Wins t q.winner y) ∧ Readable c q ∧
      ∀ w last, History c q (w,MigrationCTL.Phase.pinned,running) last → ∀ kept : Bool,
      let p := phase w five n
      ∃ bound, History c q (w,p,running) bound ∧
        Above (MigrationCTL.version w (chosen p kept)) bound ∧
        AG engine (w,p,recovered (chosen p kept)) (guarantee engine bound))

theorem pagePlan (r : Raw) (new : Buffer) (prev : Option (N × N))
    (pending : Option Layout) (n : Nat)
    (a : Inputs) (head : Word) (hs : List Header) (total count : Size)
    (size : count.val = hs.length)
    (counted : replica.valid_page_count total count = ok true)
    (each : ∀ i (hi : i < hs.length), ∃ b : Buffer, sizedRead a head i hs[i] b ∧
      replica.valid_base hs[i].left hs[i].right = ok true ∧
      ∃ j : Size, j.val = i ∧ replica.valid_page_len total j b.len = ok true) :
    ∃ bs, ∃ old : Buffer, loadAll (checkedRead head (readFrame a)) 0 hs = some bs ∧
      bs.length = count.val ∧ old.val = joinedPages bs ∧ old.val.length = total.val ∧
      (∀ sum, finalCheck a.crc old total sum = ok true ↔ a.crc (raw old.val) = sum) ∧
      folding.sum source (bs.map (fun x => cap x.val.length)) = ok (some (cap total.val)) ∧
      let obs := input {r with history := cap total.val, depth := cap count.val}
        old.val new.val [] (chunks old.val new.val) a.five prev
      (∀ k, (observed obs k).depth.val = count.val ∧ (observed obs k).retained.val = total.val) ∧
      planSafe obs .page pending a.five n := by
  obtain ⟨bs,load,len,_⟩ := pageLoad a head hs total count size counted each
  have fit : (joinedPages bs).length ≤ Usize.max := by
    rw [show (joinedPages bs).length = total.val from len]
    scalar_tac
  let old := Slice.from (joinedPages bs) fit
  have eq : old.val = joinedPages bs := by simp [old]
  have length : old.val.length = total.val := by rw [eq]; exact len
  refine ⟨bs,old,load,(paired _ _ _ _ load).1.trans size.symm,eq,length,?_,pageHistory bs total len,?_,?_⟩
  · intro sum
    simp [finalCheckSpec,length]
  · intro k
    exact ⟨min_eq_right (fits64 count),min_eq_right (fits64 total)⟩
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,space,_,plans⟩ := sliceEndToEnd
      {r with history := cap total.val, depth := cap count.val} old new (Slice.new Std.U8)
      a.five prev .page pending n
    refine ⟨space,?_⟩
    rcases plans with no | ⟨q,wins,_,_,read,history⟩
    · exact Or.inl no
    · exact Or.inr ⟨q,wins,read,history⟩

/-- The retained blocks are the base plus all edit bodies. -/
theorem retainedBodies (base : Buffer) (hs : List Header) (bs : List Buffer)
    (len : bs.length = hs.length) :
    retained base (hs.zipWith attach bs) = base::bs := by
  unfold retained
  congr 1
  induction hs generalizing bs with
  | nil => cases bs <;> simp_all
  | cons h hs ih =>
    cases bs with
    | nil => simp at len
    | cons b bs =>
      have tail := ih bs (by simpa using len)
      simp [tail,attach] at *

theorem replayFinal (r : Raw) (new : Buffer) (h : Header) (hs : List Header)
    (a : Inputs) (allow : Reserve) (head : Word)
    (count : Size) (size : count.val = (h::hs).length)
    (baseGate : replica.valid_base h.left h.right = ok true)
    (each : ∀ i (hi : i < (h::hs).length), ∃ b, sizedRead a head i (h::hs)[i] b)
    (diff : Bool) (checked : replica.replay_count count diff = ok true)
    (prev : Option (N × N)) (pending : Option Layout) (n : Nat) :
    ∃ base bs, loadAll (checkedRead head (readFrame a)) 0 (h::hs) = some (base::bs) ∧
    (base::bs).length = count.val ∧
    ∀ old total sum history, replica.replay_edits source (adapter allow)
      ((hs.zip bs).map fun x => encode (attach x.1 x.2)) base h.origin head = ok (true,old) →
    finalCheck a.crc old total sum = ok true →
    folding.sum source ((base::bs).map (fun x => cap x.val.length)) = ok (some history) →
    let image := if diff then base.val else []
    let obs := input {r with history := history, depth := cap count.val}
      old.val new.val image (chunks old.val new.val) a.five prev
    old.val.length = total.val ∧ a.crc (raw old.val) = sum ∧
    (∀ seed, old.val = ((h::hs).zipWith attach (base::bs)).foldl splice seed) ∧
    (∀ k, (observed obs k).depth.val = count.val ∧
      (observed obs k).retained.val = (joinedPages (base::bs)).length) ∧
    planSafe obs (if diff then .differential else .log) pending a.five n := by
  obtain ⟨base,bs,load,len,plan⟩ := envelopePlan r new h hs a allow head count size
    baseGate each diff a.five checked prev pending n
  refine ⟨base,bs,load,by simp [size,len],?_⟩
  intro old total sum history run accepted stored
  have bodies := retainedBodies base hs bs len
  rw [← bodies] at stored
  obtain ⟨image,_,stats,safe⟩ := plan old history run stored
  obtain ⟨length,crc⟩ := (finalCheckSpec _ _ _ _).mp accepted
  have depth : (hs.zipWith attach bs).length + 1 = count.val := by simp [size,len]
  rw [depth,bodies] at stats
  rw [depth] at safe
  refine ⟨length,crc,image,?_,safe⟩
  simpa [joinedPages,List.length_flatten,Function.comp_def] using stats

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaStorage
