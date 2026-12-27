import ReplicaSealWrite

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage ReplicaName ReplicaNamespace
open scoped Classical
noncomputable section

abbrev PairDigest := Payload → Payload → Std.U32

def splitDigest (f : PairDigest) (n : Nat) : Digest :=
  fun bytes => f (bytes.take n) (bytes.drop n)

def pairAdapter : replica.PairChecksum PairDigest where
  pair f x y := ok (f (raw x.val) (raw y.val))

theorem partsSpec (b : Buffer) (n : Size) :
    ∃ x y, replica.checksum_parts b n = ok (x,y) ∧
      x.val = b.val.take n.val ∧ y.val = b.val.drop n.val := by
  simp only [replica.checksum_parts]
  split
  next gt =>
    have le : b.val.length ≤ n.val := Nat.le_of_lt gt
    simp [core.slice.Slice.split_at,List.splitAt_eq,List.take_of_length_le le,
      List.drop_eq_nil_of_le le]
  next small =>
    have le : n.val ≤ b.val.length := le_of_not_gt small
    simp [core.slice.Slice.split_at,List.splitAt_eq,le]

theorem digestSpec (f : PairDigest) (n : Size) (bytes : Buffer) :
    replica.SplitDigest.Insts.Persist_collections_proof_kernelReplicaChecksum.digest pairAdapter ⟨f,n⟩ bytes = ok (splitDigest f n.val (raw bytes.val)) := by
  obtain ⟨x,y,run,hx,hy⟩ := partsSpec bytes n
  simp [
    replica.SplitDigest.Insts.Persist_collections_proof_kernelReplicaChecksum.digest,pairAdapter,run,splitDigest,raw,hx,hy]

theorem openParts (f : PairDigest) (bytes pre : Buffer) :
    replica.open_sealed pairAdapter f bytes pre =
      replica.open_envelope adapter bytes pre (splitDigest f pre.val.length) := by
  unfold replica.open_sealed
  simp only [replica.open_envelope,digestSpec,adapter]
  rfl

theorem partsJoin (f : PairDigest) (x y : Payload) :
    splitDigest f x.length (x ++ y) = f x y := by simp [splitDigest]

theorem pairLengths (f : PairDigest) (pre body : Buffer) :
    splitDigest f pre.val.length (raw pre.val ++ raw body.val) = f (raw pre.val) (raw body.val) := by
  simpa [raw] using partsJoin f (raw pre.val) (raw body.val)

def wire (f : PairDigest) (pre body : Payload) :=
  pre ++ body ++ digestBytes (f pre body)

theorem wireContent (f : PairDigest) (p q x y : Payload) :
    wire f p x = wire f q y → p ++ x = q ++ y := by
  intro eq
  have size := congrArg List.length eq
  simp [wire,digestBytes] at size
  have same : (p ++ x).length = (q ++ y).length := by simp only [List.length_append]; omega
  have strip (a b : Payload) : (wire f a b).take (a ++ b).length = a ++ b := by
    rw [wire,List.take_left]
  have cut := congrArg (List.take (p ++ x).length) eq
  rw [strip,same,strip] at cut
  exact cut

theorem pairOpenIff (f : PairDigest) (bytes pre out : Buffer) :
    replica.open_sealed pairAdapter f bytes pre = ok (some out) ↔
      raw bytes.val = wire f (raw pre.val) (raw out.val) := by
  rw [openParts,openIff,sealedBytes,pairLengths,wire]

theorem pairTotal (f : PairDigest) (bytes pre : Buffer) :
    ∃ out, replica.open_sealed pairAdapter f bytes pre = ok out := by
  rw [openParts]
  exact openTotal _ _ _

theorem pairGeneration {n : Nat} {xs : List Gen} (live : Live n xs)
    (writer reader : Gen) (hw : writer ∈ xs) (hr : reader ∈ xs)
    (f : PairDigest) (body : Payload) (bytes pre out : Buffer)
    (written : raw bytes.val = wire f (name writer) body)
    (requested : raw pre.val = name reader) :
    replica.open_sealed pairAdapter f bytes pre = ok (some out) ↔
      writer = reader ∧ body = raw out.val := by
  rw [pairOpenIff,written,requested]
  constructor
  · intro eq
    exact (liveSeparation live _ _ hw hr _ _).mp (wireContent _ _ _ _ _ eq)
  · rintro ⟨rfl,rfl⟩; rfl

open ByteWrite (Events)
open ReplicaAdapter ReplicaPipeline
open Adaptive.TypedGraph Adaptive.TypedGraph.AdaptiveReplication
open PersistCollections RepeatedRecoveryCTL RecoveryCTL.Mode
open MigrationCTL (engine)
open Replication (chosen)

/-- The extracted calls use identical arguments. No equation relating
    two checksum algorithms or two chunkings is needed. -/
theorem pairCut (five : Bool) (i : Nat) (inRange : i < if five then 5 else 3)
    (create sync : Bool) (es : Events) (pre body : Buffer)
    (f : PairDigest)
    {c q w last} (h : History c q (w,MigrationCTL.Phase.pinned,running) last) (kept : Bool) :
    ∃ a done rest out, replica.seal_trailer pairAdapter f pre body = ok a ∧
      replica.stage_slot (slot create sync) (es,[]) pre body (Array.to_slice a) =
        ok (done,rest,out) ∧
      (if done then create = true ∧ sync = true ∧
         raw out = wire f (raw pre.val) (raw body.val) ∧
         ∀ bytes : Buffer, bytes.val = out →
           replica.open_sealed pairAdapter f bytes pre = ok (some body)
       else (∃ tail, raw out ++ tail = wire f (raw pre.val) (raw body.val)) ∧
         replica.publish ReplicaAdapter.device (i+1,[]) five =
           ok (.Rejected,0,(before five).take (i+2)) ∧
         let cut := phase w five (i+1)
         chosen cut kept = .source ∧ ∃ bound, History c q (w,cut,running) bound ∧
           Above (MigrationCTL.version w .source) bound ∧
           AG engine (w,cut,recovered .source) (guarantee engine bound)) := by
  obtain ⟨a,done,rest,out,tr,run,post⟩ := sealedCut five i inRange create sync es pre body
    (splitDigest f pre.val.length) (f (raw pre.val) (raw body.val))
    (pairLengths f pre body).symm h kept
  refine ⟨a,done,rest,out,?_,run,?_⟩
  · simp only [replica.seal_trailer,pairAdapter,bind_ok,tr]
  · simpa only [openParts,wire,sealedBytes,pairLengths] using post


theorem pairVote {n : Nat} {xs : List Gen} (live : Live n xs)
    (writer reader : Gen) (hw : writer ∈ xs) (hr : reader ∈ xs)
    (f : PairDigest) (body : Payload) (pre : Buffer) (requested : raw pre.val = name reader)
    (sizes : ReplicaSize.Slots) (slots : Slots) (rows : List ReplicaSize.Row)
    (len : Word) (expected : Size)
    (metadata : sizes.val = rows.map Prod.fst)
    (io : slots.val = rows.map (ReplicaSize.gated len))
    (configured : rows.length = (width reader.2.1).val)
    (size : len.val = expected.val)
    (length : (wire f (name writer) body).length = expected.val)
    (copies : (width reader.2.1).val / 2 <
      ((rows.map (ReplicaSize.gated len)).map value).count
        (some (wire f (name writer) body))) :
    let s := exactSlots expected slots
    replica.majority_size sizes reader.2.1 = ok (some len) ∧
    ∃ idx bytes, replica.majority s reader.2.1 = ok idx ∧ picked s idx = some bytes ∧
      (writer = reader → ∃ out, replica.open_sealed pairAdapter f bytes pre = ok (some out) ∧ raw out.val = body) ∧
      ∀ out, replica.open_sealed pairAdapter f bytes pre = ok (some out) ↔
        writer = reader ∧ body = raw out.val := by
  intro s
  obtain ⟨sizeRun,_,idx,vote,found⟩ := ReplicaSize.twoStage sizes slots rows _
    len expected _ metadata io configured size length copies
  rw [← pickedRaw] at found
  change (picked s idx).map _ = _ at found
  cases h : picked s idx with
  | none => simp [h] at found
  | some bytes =>
    rw [h,Option.map_some,Option.some.injEq] at found
    refine ⟨sizeRun,idx,bytes,vote,h,?_,fun out =>
      pairGeneration live writer reader hw hr f body bytes pre out found requested⟩
    intro same
    have fits : (body.map unpack).length ≤ Usize.max := by
      have len := congrArg List.length found
      simp [raw,wire,digestBytes] at len
      rw [List.length_map]
      exact Nat.le_trans (by omega : body.length ≤ bytes.val.length) bytes.property
    let out := Slice.from (body.map unpack) fits
    have val : raw out.val = body := by
      simp [out,raw,List.map_map,Function.comp_def,unpack,UScalar.ofNatCore_val_eq]
    exact ⟨out,(pairGeneration live writer reader hw hr f body bytes pre out found requested).mpr
      ⟨same,val.symm⟩,val⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
