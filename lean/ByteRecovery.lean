import Integrated
import Physical

namespace PersistCollections.BPlusTree.Cow.Physical

/-- Only offsets in this manifest are byte offsets. The history model uses
    logical slots. Generation numbers index the proof's publication history. -/
structure Image where
  durable : Bytes
  roots : Nat → Manifest

def genesis (name : String) : Image := ⟨[], fun _ => emptyManifest name⟩

def load (codec : Codec) (file : Bytes) (m : Manifest) : Option View :=
  match m.tree with
  | none => some ⟨m, none⟩
  | some link => (reopenTree codec file m.endPos link).map (fun tree => ⟨m, some tree⟩)

/-- Unknown suffixes include partial headers, bodies, CRCs, and earlier orphan data. -/
def Backed (codec : Codec) (s : History) (image : Image) : Prop :=
  ∀ v ∈ s.candidates, (image.roots v.number).endPos ≤ image.durable.length ∧
    ∀ suffix, (load codec (image.durable ++ suffix) (image.roots v.number)).map View.contents =
      some v.view.contents

def physicalRoot (v : View) (file : Bytes) (root : Option Link) : Manifest :=
  { v.manifest with endPos := file.length, tree := root }

/-- A completed write starts at the observed EOF, including any orphan bytes.
    An empty tree needs no page and preserves its allocation counter. -/
inductive WrittenTree (codec : Codec) (prior : Bytes) : Option Page → Bytes → Option Link → Prop where
  | empty (fits : prior.length ≤ maxId) : WrittenTree codec prior none prior none
  | tree (root : Child) (fuel : Nat)
      (ok : writeTree codec fuel prior root = some (file, link)) :
      WrittenTree codec prior (some root.2) file (some link)
  | shared (appended : Bytes) (stored : Stored codec (prior ++ appended) link tree)
      (fits : (prior ++ appended).length ≤ maxId) :
      WrittenTree codec prior (some tree) (prior ++ appended) (some link)

theorem WrittenTree.spec (written : WrittenTree codec prior v.tree file link) :
    (∃ bytes, file = prior ++ bytes) ∧
    ∀ tail, (load codec (file ++ tail) (physicalRoot v file link)).map View.contents =
      some v.contents := by
  generalize eq : v.tree = tree at written
  cases written with
  | empty =>
    exact ⟨⟨[], by simp⟩, fun _ => by simp [load, physicalRoot, View.contents, eq]⟩
  | tree root fuel ok =>
    obtain ⟨extendsFile, _, _⟩ := writeTree_roundtrip codec fuel prior root file _ [] ok
    refine ⟨extendsFile, fun tail => ?_⟩
    have read := (writeTree_roundtrip codec fuel prior root file _ tail ok).2.2
    simp [load, physicalRoot, read, View.contents, eq]
  | shared appended stored fits =>
    refine ⟨⟨appended, rfl⟩, fun tail => ?_⟩
    have read := reopen_written stored tail fits
    simp only [List.append_assoc, List.length_append] at read
    simp [load, physicalRoot, read, View.contents, eq]

def publish (s : History) (image : Image) (v : View) (file : Bytes) (link : Option Link) : Image :=
  ⟨file, fun n => if n = s.nextGeneration then physicalRoot v file link else image.roots n⟩

theorem publish_backed (valid : s.Valid depth name) (backed : Backed codec s image)
    (written : WrittenTree codec (image.durable ++ orphan) v.tree file link)
    (txn : Transaction) :
    Backed codec (s.afterRename txn v) (publish s image v file link) := by
  obtain ⟨⟨bytes, layout⟩, read⟩ := written.spec
  intro candidate member
  change candidate ∈ s.candidates ++ [⟨s.nextGeneration, v⟩] at member
  rcases List.mem_append.mp member with old | fresh
  · have ne := Nat.ne_of_lt (valid.2 candidate old).2.1
    obtain ⟨bound, prior⟩ := backed candidate old
    simp only [publish, ne, ite_false]
    constructor
    · rw [layout, List.length_append, List.length_append]
      omega
    · intro tail
      rw [layout, List.append_assoc, List.append_assoc]
      exact prior _
  · have eq := List.mem_singleton.mp fresh
    subst candidate
    simp only [publish, ite_true]
    exact ⟨Nat.le_refl _, read⟩

/-- Each rename publishes a synced page image and its byte manifest as a
    single generation. Failed writes have no rename and may leave any suffix.
    Restart retains only the guaranteed prefix. Later writers observe EOF anew. -/
inductive ByteRun (depth : Nat) (name : String) (codec : Codec) : History → Image → Prop where
  | initialStore : ByteRun depth name codec (initial name) (genesis name)
  | syncOnly (run : ByteRun depth name codec s image) (extra : Bytes) :
      ByteRun depth name codec s { image with durable := image.durable ++ extra }
  | rename (run : ByteRun depth name codec s image)
      (operation : Operation depth name s (s.afterRename txn v))
      (written : WrittenTree codec (image.durable ++ orphan) v.tree file link) :
      ByteRun depth name codec (s.afterRename txn v) (publish s image v file link)
  | confirm (run : ByteRun depth name codec s image) :
      ByteRun depth name codec s.afterConfirm image
  | restart (run : ByteRun depth name codec s image)
      (crash : Restart s kind disk next) : ByteRun depth name codec next image

theorem ByteRun.invariant (run : ByteRun depth name codec s image) :
    Run depth name (initial name) s ∧ Backed codec s image := by
  induction run with
  | initialStore =>
    refine ⟨.nil _, ?_⟩
    intro v member
    have eq : v = (initial name).confirmed := by simpa [initial, History.candidates] using member
    subst v
    exact ⟨Nat.le_refl _, fun _ => rfl⟩
  | syncOnly _ extra ih =>
    refine ⟨ih.1, ?_⟩
    intro v member
    obtain ⟨bound, read⟩ := ih.2 v member
    simp only [List.length_append, List.append_assoc]
    exact ⟨Nat.le_trans bound (Nat.le_add_right _ _), fun tail => read (extra ++ tail)⟩
  | rename _ operation written ih =>
    have valid := (ih.1.preserves (empty_invariant depth name)).1.1
    exact ⟨ih.1.snoc operation, publish_backed valid ih.2 written _⟩
  | confirm _ ih =>
    refine ⟨ih.1.snoc .confirm, ?_⟩
    intro v member
    have valid := (ih.1.preserves (empty_invariant depth name)).1.1
    apply ih.2
    simp only [History.candidates, History.afterConfirm, List.mem_singleton] at member
    rw [member]
    exact valid.1
  | restart _ crash ih =>
    refine ⟨ih.1.snoc (.restart crash), ?_⟩
    cases crash <;> exact ih.2

/-- The same surviving generation drives both readers. The byte reader has
    only a physical manifest and a possibly torn file, never a cached tree. -/
theorem recover_bytes (run : ByteRun depth name codec s image)
    (crash : Restart s kind disk next) (suffix : Bytes) :
    let m := image.roots next.visible.number
    Invariant depth name next ∧ Recent next.visible s.confirmed ∧
      m.endPos ≤ image.durable.length ∧
      reopen depth name disk = some next.visible.view ∧
      (load codec (image.durable ++ suffix) m).map View.contents =
        some next.visible.view.contents ∧
      ∃ r, Represents next.visible.view r := by
  obtain ⟨inv, floor, logical, witness⟩ := recover_after_run run.invariant.1 crash
  obtain ⟨bound, read⟩ := (run.restart crash).invariant.2 next.visible inv.1.1
  exact ⟨inv, floor, bound, logical, read suffix, witness⟩

/-- In particular the crash may fall at any byte of a write, before the
    root switch. This includes zero bytes and the complete unpublished file. -/
theorem recover_partial_write (run : ByteRun depth name codec s image)
    (crash : Restart s kind disk next) (orphan : Bytes)
    (written : WrittenTree codec (image.durable ++ orphan) tree file link) (cut : Nat) :
    Recent next.visible s.confirmed ∧
    (load codec (file.take (image.durable.length + orphan.length + cut))
      (image.roots next.visible.number)).map View.contents = some next.visible.view.contents := by
  have extendsFile : ∃ bytes, file = (image.durable ++ orphan) ++ bytes := by
    cases written with
    | empty => exact ⟨[], by simp⟩
    | tree root fuel ok => exact (writeTree_roundtrip _ _ _ _ _ _ [] ok).1
    | shared appended _ _ => exact ⟨appended, rfl⟩
  obtain ⟨bytes, layout⟩ := extendsFile
  have h := recover_bytes run crash (orphan ++ bytes.take cut)
  refine ⟨h.2.1, ?_⟩
  have takePrefix (xs ys : Bytes) : (xs ++ ys).take (xs.length + cut) = xs ++ ys.take cut := by
    induction xs with
    | nil => simp
    | cons x xs ih => simp [Nat.succ_add, ih]
  rw [layout, ← List.length_append, takePrefix, List.append_assoc]
  exact h.2.2.2.2.1

/-- Directory confirmation removes the old alternatives. A later power loss
    before the next rename must recover this exact logical view. -/
theorem recover_confirmed (run : ByteRun depth name codec s image)
    (crash : Restart s.afterConfirm kind disk next) (suffix : Bytes) :
    next.visible = s.visible ∧
      (load codec (image.durable ++ suffix) (image.roots next.visible.number)).map View.contents =
        some s.visible.view.contents := by
  have eq : next.visible = s.visible := by
    cases crash with
    | process => rfl
    | power v _ possible _ =>
      change v = s.visible
      simpa [History.afterConfirm, History.candidates] using possible
  have read := (recover_bytes run.confirm crash suffix).2.2.2.2.1
  rw [eq] at read ⊢
  exact ⟨rfl, read⟩

end PersistCollections.BPlusTree.Cow.Physical
