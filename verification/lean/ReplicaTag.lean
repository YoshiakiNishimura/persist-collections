import ReplicaStrip

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaStorage
open Aeneas Aeneas.Std Result ReplicaVote
noncomputable section

set_option maxHeartbeats 1000000 in
theorem tagSpec (o : Word) (i : Size) :
    ∃ a, replica.frame_tag o i = ok a ∧ raw (Array.to_slice a).val = tag o i.val := by
  simp [replica.frame_tag,-BitVec.ushiftRight_eq,lift,HShiftRight.hShiftRight,UScalar.shiftRight_IScalar,
    UScalar.shiftRight,IScalar.toNat,Array.to_slice,Array.make,raw,tag,little,List.range_succ]
  have byte (n : Nat) : UInt8.ofNat (n % 256) = UInt8.ofNat n := by
    apply UInt8.toNat_inj.mp
    simp
  simp only [byte,UScalar.val,BitVec.ushiftRight_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  have wide : (BitVec.setWidth 64 i.bv).toNat = i.bv.toNat := by
    change (UScalar.cast .U64 i).val = i.val
    rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt]
    have h := i.hBounds
    change i.val < 2^System.Platform.numBits at h
    change i.val < 2^64
    rcases System.Platform.numBits_eq with e|e <;> rw [e] at h <;> omega
  simp only [wide,true_and]

/-- The two Rust call sites share the same tag, including the usize cast. -/
theorem wireTag (o : Word) (i : Size) (a : Array Std.U8 16#usize)
    (run : replica.frame_tag o i = ok a) :
    raw a.val = tag o i.val := by
  obtain ⟨b,eq,bytes⟩ := tagSpec o i
  have e := Result.ok_injective (eq.symm.trans run)
  subst b
  simpa [Array.to_slice] using bytes

theorem distinctTags (o p : Word) (i j : Size)
    (equal : replica.frame_tag o i = replica.frame_tag p j) :
    o = p ∧ i = j := by
  obtain ⟨a,run,bytes⟩ := tagSpec o i
  have other := wireTag p j a (equal.symm.trans run)
  have bound (x : Size) : x.val < 2^64 := by
    have h := x.hBounds
    change x.val < 2^System.Platform.numBits at h
    rcases System.Platform.numBits_eq with e|e <;> rw [e] at h <;> omega
  obtain ⟨ho,hi⟩ := tagInj o p i.val j.val (bound i) (bound j)
    ((wireTag o i a run).symm.trans other)
  exact ⟨ho,UScalar.eq_of_val_eq hi⟩

def taggedRead (s : Slots) (five : Bool) (o : Word) (i len : Size)
    (crc : Checksum) (sum : UInt32) : Result (Option Buffer) := do
  let a ← replica.frame_tag o i
  readSlots s five (Array.to_slice a) len crc sum

theorem taggedReadSpec (s : Slots) (five : Bool) (o : Word) (i len : Size)
    (crc : Checksum) (sum : UInt32) :
    taggedRead s five o i len crc sum =
      ok (selected ⟨s,five,decodeFrame crc o i.val len.val sum⟩) := by
  obtain ⟨a,run,bytes⟩ := tagSpec o i
  rw [taggedRead,run,bind_ok]
  exact readSlotsSpec _ _ _ _ _ _ _ _ bytes

theorem taggedReadIff (s : Slots) (five : Bool) (o : Word) (i len : Size)
    (crc : Checksum) (sum : UInt32) (b : Buffer) :
    taggedRead s five o i len crc sum = ok (some b) ↔
    s.val.length = (width five).val ∧
    (width five).val / 2 < (s.val.map value).count (some (tag o i.val ++ raw b.val)) ∧
    len.val = b.val.length ∧ sum = crc (raw b.val) := by
  rw [taggedReadSpec,Result.ok.injEq,selectionIff]

/-- For every in-bounds index use the extracted reader. An index comes
    from the manifest length, so no separate cast bound is required. -/
def readsAt (a : Inputs) (head : Word) (n : Nat) (h : Header) (b : Buffer) : Prop :=
  replica.valid_origin h.origin head = ok true ∧
  ∃ i len : Size, i.val = n ∧ len.val = a.len n ∧
    taggedRead (a.slots n) a.five h.origin i len a.crc (a.sum n) = ok (some b)

theorem readsAtIff (a : Inputs) (head : Word) (n : Nat) (h : Header) (b : Buffer)
    (fits : n < 2^UScalarTy.Usize.numBits) :
    readsAt a head n h b ↔
    replica.valid_origin h.origin head = ok true ∧
    (a.slots n).val.length = (width a.five).val ∧
    (width a.five).val / 2 < ((a.slots n).val.map value).count
      (some (tag h.origin n ++ raw b.val)) ∧
    a.len n = b.val.length ∧ a.sum n = a.crc (raw b.val) := by
  constructor
  · rintro ⟨valid,i,len,hi,hl,run⟩
    rw [taggedReadIff,hi,hl] at run
    exact ⟨valid,run⟩
  · rintro ⟨valid,size,maj,len,sum⟩
    refine ⟨valid,UScalar.ofNatCore n fits,b.len,rfl,?_,?_⟩
    · exact len.symm
    · rw [taggedReadIff]
      exact ⟨size,maj,rfl,sum⟩

theorem taggedLoad (a : Inputs) (head : Word) (hs : List Header) (bs : List Buffer)
    (count : Size) (size : count.val = hs.length) (pairedSize : hs.length = bs.length)
    (each : ∀ i (hi : i < hs.length) (bi : i < bs.length), readsAt a head i hs[i] bs[i]) :
    loadAll (checkedRead head (readFrame a)) 0 hs = some bs := by
  apply frameLoad _ _ _ _ pairedSize
  intro i hi bi
  have fit := (hi.trans_le size.ge).trans count.hBounds
  exact (readsAtIff _ _ _ _ _ fit).mp (each i hi bi)

open Planner.Folding (source)
open ReplicaAdapter ReplicaCost ReplicaPipeline
open Adaptive.TypedGraph Adaptive.TypedGraph.AdaptiveReplication
open PersistCollections RepeatedRecoveryCTL RecoveryCTL.Mode
open MigrationCTL (engine)
open Replication (chosen)

/-- Derive the entire payload list from successful indexed reads. -/
theorem indexedLoad (a : Inputs) (head : Word) (hs : List Header)
    (count : Size) (size : count.val = hs.length)
    (each : ∀ i (hi : i < hs.length), ∃ b, readsAt a head i hs[i] b) :
    ∃ bs, loadAll (checkedRead head (readFrame a)) 0 hs = some bs := by
  let pick (i : Fin hs.length) := Classical.choose (each i.val i.isLt)
  refine ⟨List.ofFn pick,taggedLoad a head hs _ count size (by simp) ?_⟩
  intro i hi bi
  rw [List.getElem_ofFn]
  exact Classical.choose_spec (each i hi)

theorem taggedPlan (r : Raw) (new : Buf) (h : Header) (hs : List Header)
    (a : Inputs) (allow : Reserve) (head : Word)
    (count : Size) (size : count.val = (h::hs).length)
    (each : ∀ i (hi : i < (h::hs).length), ∃ b, readsAt a head i (h::hs)[i] b)
    (diff five : Bool) (checked : replica.replay_count count diff = ok true)
    (prev : Option (N × N)) (pending : Option Layout) (n : Nat) :
    ∃ base bs, loadAll (checkedRead head (readFrame a)) 0 (h::hs) = some (base::bs) ∧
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
    old.val = ps.foldl splice base.val ∧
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
  obtain ⟨blocks,load⟩ := indexedLoad a head (h::hs) count size each
  cases blocks with
  | nil =>
    have len := (paired _ _ _ _ load).1
    simp at len
  | cons base bs =>
    refine ⟨base,bs,load,?_⟩
    intro old total run sum
    exact manifestPlan allow r base old new h hs bs (readFrame a) head load
      count size run diff five checked prev pending n total sum

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaStorage
