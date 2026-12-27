import ReplicaTag

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaStorage
open Aeneas Aeneas.Std Result
noncomputable section

theorem frameSize (n : Std.Usize) :
    (replica.frame_len n = ok none ↔ Usize.max < n.val + 16) ∧
    (∀ k, replica.frame_len n = ok (some k) ↔ k.val = n.val + 16) := by
  have spec := Usize.checked_add_bv_spec n 16#usize
  cases eq : Usize.checked_add n 16#usize with
  | none =>
    rw [eq] at spec
    have overflow : Usize.max < n.val + 16 := spec
    refine ⟨by simp [replica.frame_len,eq,overflow],?_⟩
    intro k
    have bound : k.val ≤ Usize.max := by scalar_tac
    simp [replica.frame_len,eq]
    omega
  | some v =>
    rw [eq] at spec
    have bound : n.val + 16 ≤ Usize.max := spec.1
    have val : v.val = n.val + 16 := spec.2.1
    simp [replica.frame_len,eq,not_lt.mpr bound]
    intro k
    rw [← val]
    exact ⟨fun e => by rw [e],fun e => UScalar.eq_of_val_eq e.symm⟩

theorem baseSpec (l r : Std.Usize) :
    replica.valid_base l r = ok true ↔ l.val = 0 ∧ r.val = 0 := by
  have zero (x : Std.Usize) : x = 0#usize ↔ x.val = 0 :=
    ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
  simp [replica.valid_base,zero]
  split <;> simp_all

open ReplicaVote

/-- Exact size comes from the selected slice, including the tag. -/
theorem winnerLength (s : Slots) (five : Bool) (o : Word) (i len : Size)
    (crc : Checksum) (sum : UInt32) (b : Buffer)
    (run : taggedRead s five o i len crc sum = ok (some b)) :
    ∃ bytes, picked s (Classical.choose (exactSelect s five)) = some bytes ∧
      raw bytes.val = tag o i.val ++ raw b.val ∧
      replica.frame_len len = ok (some bytes.len) ∧ bytes.val.length = len.val + 16 := by
  rw [taggedReadSpec,Result.ok.injEq] at run
  change (lookup s (Classical.choose (exactSelect s five))).bind
    (decodeFrame crc o i.val len.val sum) = some b at run
  rw [← pickedRaw] at run
  cases eq : picked s (Classical.choose (exactSelect s five)) with
  | none => simp [eq] at run
  | some bytes =>
    simp only [eq,Option.map_some,Option.bind_some] at run
    obtain ⟨frame,size,_⟩ := (acceptedFrame _ _ _ _ _ _ _).mp run
    have length := congrArg List.length frame
    simp [tagLength,raw] at length
    have exactLen : bytes.val.length = len.val + 16 := by omega
    exact ⟨bytes,rfl,frame,((frameSize len).2 bytes.len).mpr exactLen,exactLen⟩

def sizedRead (a : Inputs) (head : Word) (n : Nat) (h : Header) (b : Buffer) : Prop :=
  replica.valid_origin h.origin head = ok true ∧
  ∃ i len actual : Size, i.val = n ∧ len.val = a.len n ∧
    replica.frame_len len = ok (some actual) ∧ actual.val = a.len n + 16 ∧
    taggedRead (a.slots n) a.five h.origin i len a.crc (a.sum n) = ok (some b)

theorem sizedReadIff (a : Inputs) (head : Word) (n : Nat) (h : Header) (b : Buffer) :
    sizedRead a head n h b ↔ readsAt a head n h b := by
  constructor
  · rintro ⟨valid,i,len,_,hi,hl,_,_,run⟩
    exact ⟨valid,i,len,hi,hl,run⟩
  · rintro ⟨valid,i,len,hi,hl,run⟩
    obtain ⟨bytes,_,_,gate,length⟩ := winnerLength _ _ _ _ _ _ _ _ run
    refine ⟨valid,i,len,bytes.len,hi,hl,gate,?_,run⟩
    rw [← hl]
    exact length

/-- A valid base replaces every previous byte, even for a nonempty seed. -/
theorem baseReset (h : Header) (base : Buffer)
    (gate : replica.valid_base h.left h.right = ok true) (seed : List Std.U8) :
    splice seed (attach h base) = base.val := by
  obtain ⟨l,r⟩ := (baseSpec _ _).mp gate
  simp [splice,attach,l,r]

theorem resetIff (h : Header) (base : Buffer) :
    replica.valid_base h.left h.right = ok true ↔
      ∀ seed, splice seed (attach h base) = base.val := by
  refine ⟨baseReset h base,?_⟩
  intro reset
  have len := congrArg List.length (reset [0#u8])
  simp only [splice,attach,List.length_append,List.length_take,List.length_drop,
    List.length_cons,List.length_nil] at len
  rw [baseSpec]
  omega

open Planner.Folding (source)
open ReplicaAdapter ReplicaCost ReplicaPipeline
open Adaptive.TypedGraph Adaptive.TypedGraph.AdaptiveReplication
open PersistCollections RepeatedRecoveryCTL RecoveryCTL.Mode
open MigrationCTL (engine)
open Replication (chosen)

theorem envelopePlan (r : Raw) (new : Buf) (h : Header) (hs : List Header)
    (a : Inputs) (allow : Reserve) (head : Word)
    (count : Size) (size : count.val = (h::hs).length)
    (baseGate : replica.valid_base h.left h.right = ok true)
    (each : ∀ i (hi : i < (h::hs).length), ∃ b, sizedRead a head i (h::hs)[i] b)
    (diff five : Bool) (checked : replica.replay_count count diff = ok true)
    (prev : Option (N × N)) (pending : Option Layout) (n : Nat) :
    ∃ base bs, loadAll (checkedRead head (readFrame a)) 0 (h::hs) = some (base::bs) ∧
    bs.length = hs.length ∧
    ∀ old total, replica.replay_edits source (adapter allow)
      ((hs.zip bs).map fun x => encode (attach x.1 x.2)) base h.origin head = ok (true,old) →
    folding.sum source ((retained base (hs.zipWith attach bs)).map (fun x => cap x.val.length)) =
      ok (some total) →
    let ps := hs.zipWith attach bs
    let raw := {r with history := total, depth := cap (ps.length+1)}
    let active : Layout := if diff then .differential else .log
    let image := if diff then base.val else []
    let obs := input raw old.val new.val image (chunks old.val new.val) five prev
    let c : Control := ⟨active,pending⟩
    (∀ seed, old.val = (attach h base :: ps).foldl splice seed) ∧
    (∀ p ∈ ps, h.origin.val < p.origin.val ∧ p.origin.val ≤ head.val) ∧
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
  have accepted : ∀ i (hi : i < (h::hs).length), ∃ b, readsAt a head i (h::hs)[i] b := by
    intro i hi
    obtain ⟨b,run⟩ := each i hi
    exact ⟨b,(sizedReadIff _ _ _ _ _).mp run⟩
  obtain ⟨base,bs,loaded,plan⟩ := taggedPlan r new h hs a allow head count size
    accepted diff five checked prev pending n
  have lengths := (paired _ _ _ _ loaded).1
  refine ⟨base,bs,loaded,by simpa using lengths,?_⟩
  intro old total run sum
  obtain ⟨image,rest⟩ := plan old total run sum
  refine ⟨fun seed => ?_,rest⟩
  rw [List.foldl_cons,baseReset h base baseGate]
  exact image

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaStorage
