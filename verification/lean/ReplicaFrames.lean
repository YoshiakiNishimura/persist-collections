import ReplicaOrigins

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage ReplicaName ReplicaNamespace
open scoped Classical
noncomputable section
open ByteWrite (Events)
open ReplicaAdapter ReplicaPipeline
open Adaptive.TypedGraph
open ReplicationUnits (Data Edit Votes)
open ReplicationUnits (literal header)

def InRange (head : Word) (os : List Word) :=
  ∀ o ∈ os, 0 < o.val ∧ o.val ≤ head.val

theorem orderedRange {head prior os} (h : Ordered head prior os) : InRange head os := by
  induction os generalizing prior with
  | nil => simp [InRange]
  | cons o os ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|mem
    · exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) h.1,h.2.1⟩
    exact ih h.2.2 x mem

theorem reusedRange {old fresh : Word} (inc : old.val < fresh.val)
    (xs ys : List Edit) (os : List Word) (h : InRange old os) :
    InRange fresh (origins fresh xs os ys) := by
  have newGood : 0 < fresh.val ∧ fresh.val ≤ fresh.val := ⟨by omega,le_rfl⟩
  induction ys generalizing xs os with
  | nil => simp [InRange,origins]
  | cons y ys ih =>
    have empty := ih [] [] (by simp [InRange])
    cases xs with
    | nil => simpa [origins,InRange] using And.intro newGood empty
    | cons x xs =>
      cases os with
      | nil => simpa [origins,InRange] using And.intro newGood empty
      | cons o os =>
        have good := h o (by simp)
        have tail := ih xs os (fun a ha => h a (by simp [ha]))
        intro z hz
        rw [origins,List.mem_cons] at hz
        rcases hz with rfl|mem
        · split <;> first | exact newGood | exact ⟨good.1,good.2.trans inc.le⟩
        exact tail z mem

def pageEntries (bytes : Data) := ReplicationUnits.plan .page bytes

inductive PageWriter : Word → Data → List Word → Prop where
  | start (head : Word) (positive : 0 < head.val) (b : Data) :
      PageWriter head b (origins head [] [] (pageEntries b))
  | step {old s os} (prior : PageWriter old s os) (head : Word)
      (inc : old.val < head.val) (next : Data) :
      PageWriter head next (origins head (pageEntries s) os (pageEntries next))

theorem pageRange {head bytes os} (h : PageWriter head bytes os) :
    os.length = (pageEntries bytes).length ∧ InRange head os := by
  induction h with
  | start head pos b =>
    exact ⟨originsLength _ _ _ _,reusedRange (old := 0#u64) pos _ _ _ (by simp [InRange])⟩
  | step _ head inc next ih => exact ⟨originsLength _ _ _ _,reusedRange inc _ _ _ ih.2⟩

def frameBytes (o : Word) (i : Size) (b : Buffer) :=
  (Array.to_slice (tagSpec o i).choose).val ++ b.val

theorem frameBound (o : Word) (i : Size) (b : Buffer) (limit : b.val.length ≤ vecLimit) :
    (frameBytes o i b).length ≤ Usize.max := by
  have tagLen := congrArg List.length (tagSpec o i).choose_spec.2
  rw [tagLength,raw,List.length_map] at tagLen
  rw [frameBytes,List.length_append,tagLen]
  have room : 32 ≤ Usize.max := by scalar_tac
  unfold vecLimit at limit
  omega

def buildFrame (o : Word) (i : Size) (b : Buffer) (limit : b.val.length ≤ vecLimit) :=
  Slice.from (frameBytes o i b) (frameBound o i b limit)

def record (o : Word) (i : Size) (b : Buffer) (crc : Checksum) (slots : Slots) : Part :=
  ⟨o,i,b.len,crc (raw b.val),slots⟩

inductive Files (five : Bool) (crc : Checksum) : Nat → List Part → List Edit → Prop where
  | nil {i} : Files five crc i [] []
  | cons {rs es} (o : Word) (i : Size) (b : Buffer) (l r : Nat) (slots : Slots)
      {as : List FileAttempt} {k : Nat} (limit : b.val.length ≤ vecLimit)
      (configured : as.length = (width five).val)
      (trace : Emitted (buildFrame o i b limit) as slots.val k) (budget : 2*k < as.length)
      (tail : Files five crc (i.val+1) rs es) :
      Files five crc i.val (record o i b crc slots::rs) (⟨l,r,raw b.val⟩::es)

theorem fileEmissions {head five crc i rs es} (files : Files five crc i rs es)
    (valid : InRange head (rs.map Part.origin)) : Emissions head five crc i rs es := by
  induction files with
  | nil => exact .nil
  | cons o i b l r slots limit configured trace budget tail ih =>
    have origin := (originSpec o head).mpr (valid o (by simp [record]))
    exact .cons rfl origin rfl rfl rfl
      ⟨_,(tagSpec o i).choose_spec.1,by simp [buildFrame,frameBytes]⟩
      configured trace budget (ih (fun x hx => valid x (by simp [hx])))

theorem pageEmissions {head bytes five crc} {rs : List Part}
    (h : PageWriter head bytes (rs.map Part.origin))
    (files : Files five crc 0 rs (pageEntries bytes)) :
    Emissions head five crc 0 rs (pageEntries bytes) := fileEmissions files (pageRange h).2

theorem chainEmissions {head diff s five crc} {rs : List Part}
    (h : Writer diff head s (rs.map Part.origin))
    (files : Files five crc 0 rs (entries s)) :
    Emissions head five crc 0 rs (entries s) :=
  fileEmissions files (orderedRange (writerInvariant h).2.2.1)

theorem frameLayout (o : Word) (i : Size) (b : Buffer) :
    raw (frameBytes o i b) = tag o i.val ++ raw b.val := by
  rw [← (tagSpec o i).choose_spec.2]
  simp [frameBytes,raw]

theorem frameIdentity (o p : Word) (i j : Size) (a b : Buffer)
    (same : raw (frameBytes o i a) = raw (frameBytes p j b)) :
    o = p ∧ i = j ∧ a = b := by
  rw [frameLayout,frameLayout] at same
  have cut (w : Word) (n : Size) (x : Payload) :
      (tag w n.val ++ x).take 16 = tag w n.val := by
    rw [← tagLength w n.val,List.take_left]
  have tags := congrArg (List.take 16) same
  rw [cut,cut] at tags
  have bound (x : Size) : x.val < 2^64 := by
    have h := x.hBounds
    change x.val < 2^System.Platform.numBits at h
    rcases System.Platform.numBits_eq with e|e <;> rw [e] at h <;> omega
  obtain ⟨origin,index⟩ := tagInj o p i.val j.val (bound i) (bound j) tags
  rw [tags,List.append_cancel_left_eq] at same
  have val := congrArg (List.map unpack) same
  rw [unpackRaw,unpackRaw] at val
  refine ⟨origin,UScalar.eq_of_val_eq index,?_⟩
  ext
  rw [val]

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
