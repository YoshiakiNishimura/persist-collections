import ByteRecovery

namespace PersistCollections.BPlusTree.Cow.Physical

/-- A protected byte range includes the length field and the entire checked payload.
    A reservation is a set of bytes, so it can cover several disjoint holes. -/
def Covers (codec : Codec) (file : Bytes) (reserved : Nat → Prop) :
    Nat → Link → Prop
  | 0, _ => True
  | d + 1, link =>
    ∃ p, (checked codec p).length ≤ 16777216 ∧
      (file.drop link.2).take (frame codec p).length = frame codec p ∧
      (∀ i < (frame codec p).length, ¬ reserved (link.2 + i)) ∧
      match p with
      | .leaf _ => True
      | .branch links => ∀ child ∈ links, Covers codec file reserved d child

def Free (codec : Codec) (s : History) (image : Image) (reserved : Nat → Prop) : Prop :=
  ∀ v ∈ s.candidates, let m := image.roots v.number
    ∀ link ∈ m.tree, Covers codec (image.durable.take m.endPos) reserved (link.2 + 1) link

structure Torn (reserved : Nat → Prop) (before after : Bytes) : Prop where
  length : after.length = before.length
  outside : ∀ i, ¬ reserved i → before[i]? = after[i]?

private theorem frame_at (codec : Codec) (file : Bytes) (addr : Nat) (p : DiskPage)
    (fits : (checked codec p).length ≤ 16777216)
    (bytes : (file.drop addr).take (frame codec p).length = frame codec p) :
    readFrame codec file addr = some p := by
  have eq := frame_local codec p [] ((file.drop addr).drop (frame codec p).length) fits
  simp only [List.nil_append, List.length_nil, readFrame, List.drop_zero] at eq
  have parts := List.take_append_drop (frame codec p).length (file.drop addr)
  rw [bytes] at parts
  rw [parts] at eq
  exact eq

theorem read_unchanged (codec : Codec) (before after : Bytes) (reserved : Nat → Prop)
    (same : ∀ i, ¬ reserved i → before[i]? = after[i]?)
    (d : Nat) (link : Link) (safe : Covers codec before reserved d link) :
    read codec before d link = read codec after d link := by
  induction d generalizing link with
  | zero => rfl
  | succ d ih =>
    obtain ⟨p, fits, bytes, outside, children⟩ := safe
    have copied : (after.drop link.2).take (frame codec p).length = frame codec p := by
      apply Eq.trans _ bytes
      apply List.ext_getElem?
      intro i
      by_cases h : i < (frame codec p).length
      · rw [List.getElem?_take_of_lt h, List.getElem?_take_of_lt h,
          List.getElem?_drop, List.getElem?_drop]
        exact (same _ (outside i h)).symm
      · simp [List.getElem?_take, h]
    rw [read, read, frame_at codec before _ p fits bytes, frame_at codec after _ p fits copied]
    cases p with
    | leaf => rfl
    | branch links =>
      have eq : links.mapM (fun c => (read codec before d c).map (c.1, ·)) =
          links.mapM (fun c => (read codec after d c).map (c.1, ·)) := by
        apply mapM_agree
        intro c hc
        rw [ih c (children c hc)]
      simp [Bind.bind, Option.bind, eq]

theorem torn_backed (backed : Backed codec s image) (free : Free codec s image reserved)
    (torn : Torn reserved image.durable after) :
    Backed codec s { image with durable := after } := by
  intro v member
  obtain ⟨bound, old⟩ := backed v member
  refine ⟨by simpa [torn.length] using bound, ?_⟩
  intro suffix
  let m := image.roots v.number
  have enough : m.endPos ≤ after.length := torn.length.symm ▸ bound
  have equal : load codec (image.durable ++ suffix) m = load codec (after ++ suffix) m := by
    cases root : m.tree with
    | none => simp [load, root]
    | some link =>
      have safe := free v member link (by simp [show (image.roots v.number).tree = some link from root])
      have eq := read_unchanged codec (image.durable.take m.endPos) (after.take m.endPos)
        reserved (fun i outside => by
          rw [List.getElem?_take, List.getElem?_take, torn.outside i outside]) _ link safe
      have beforeBound : m.endPos ≤ image.durable.length := bound
      simp only [load, root, reopenTree, List.length_append, torn.length,
        List.take_append_of_le_length beforeBound, List.take_append_of_le_length enough, eq]
  exact (congrArg (fun result => result.map View.contents) equal.symm).trans (old suffix)

/-- A concrete write cut overwrites the first k bytes of a bounded replacement. -/
def splice (file : Bytes) (start : Nat) (replacement : Bytes) : Bytes :=
  file.take start ++ replacement ++ file.drop (start + replacement.length)

theorem splice_torn (file replacement : Bytes) (start cut : Nat)
    (fits : start + replacement.length ≤ file.length) :
    Torn (fun i => start ≤ i ∧ i < start + replacement.length) file
      (splice file start (replacement.take cut)) := by
  constructor
  · simp [splice]
    omega
  · intro i outside
    unfold splice
    by_cases left : i < start
    · rw [List.append_assoc, List.getElem?_append_left (by simp; omega),
        List.getElem?_take_of_lt left]
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]
      congr 1
      simp
      omega

/-- A fresh file is built in catalog order. Each root has its own byte
    boundary. A Stored witness may share records with earlier trees. -/
inductive Copies (codec : Codec) (roots : Nat → Manifest) :
    List Generation → Bytes → Bytes → Prop where
  | done (file : Bytes) : Copies codec roots [] file file
  | write (v : Generation) (written : WrittenTree codec prior v.view.tree mid link)
      (entry : roots v.number = physicalRoot v.view mid link)
      (rest : Copies codec roots vs mid last) :
      Copies codec roots (v :: vs) prior last

theorem Copies.spec (copies : Copies codec roots vs prior last) :
    (∃ more, last = prior ++ more) ∧
    ∀ v ∈ vs, (roots v.number).endPos ≤ last.length ∧
      ∀ tail, (load codec (last ++ tail) (roots v.number)).map View.contents =
        some v.view.contents := by
  induction copies with
  | done => exact ⟨⟨[], by simp⟩, by simp⟩
  | write v written entry rest ih =>
    obtain ⟨⟨more, layout⟩, others⟩ := ih
    obtain ⟨⟨bytes, appended⟩, read⟩ := written.spec
    refine ⟨⟨bytes ++ more, by rw [layout, appended, List.append_assoc]⟩, ?_⟩
    intro w member
    rcases List.mem_cons.mp member with eq | later
    · subst w
      rw [entry, layout]
      refine ⟨by simp [physicalRoot], ?_⟩
      intro tail
      rw [List.append_assoc]
      exact read _
    · exact others w later

theorem copied_backed (copies : Copies codec fresh.roots s.candidates [] fresh.durable)
    (depth : Nat) (file : PageFile) : Backed codec (compactHistory depth s file) fresh := by
  intro moved member
  change moved ∈ s.candidates.map (movedGeneration depth s file) at member
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp member
  exact copies.spec.2 v hv

def activeImage (old fresh : Image) : Layout → Image
  | .old => old
  | .compacted => fresh

inductive Maintained (depth : Nat) (name : String) (codec : Codec) : History → Image → Prop where
  | start (run : ByteRun depth name codec s image) : Maintained depth name codec s image
  | overwrite (run : Maintained depth name codec s image)
      (free : Free codec s image reserved) (torn : Torn reserved image.durable after) :
      Maintained depth name codec s { image with durable := after }
  | rename (run : Maintained depth name codec s image)
      (op : Operation depth name s (s.afterRename txn v))
      (written : WrittenTree codec (image.durable ++ orphan) v.tree file link) :
      Maintained depth name codec (s.afterRename txn v) (publish s image v file link)
  | reclaim (run : Maintained depth name codec s image) (action : Reclaim depth s next) :
      Maintained depth name codec next image
  | confirm (run : Maintained depth name codec s image) :
      Maintained depth name codec s.afterConfirm image
  | restart (run : Maintained depth name codec s image) (crash : Restart s kind disk next) :
      Maintained depth name codec next image
  | compact (run : Maintained depth name codec s image) (pages : s.pages = some file)
      (copies : Copies codec fresh.roots s.candidates [] fresh.durable)
      (outcome : CompactCrash file (packedFile depth s file) cut disk)
      (stable : cut ≠ .renamed) :
      Maintained depth name codec (selected depth s file disk.active) (activeImage image fresh disk.active)

theorem Maintained.invariant (run : Maintained depth name codec s image) :
    Run depth name (initial name) s ∧ Backed codec s image := by
  induction run with
  | start run => exact run.invariant
  | overwrite _ free torn ih => exact ⟨ih.1, torn_backed ih.2 free torn⟩
  | rename _ op written ih =>
    exact ⟨ih.1.snoc op, publish_backed (ih.1.preserves (empty_invariant _ _)).1.1 ih.2 written _⟩
  | reclaim _ action ih =>
    refine ⟨ih.1.snoc (.reclaim action), ?_⟩
    cases action
    exact ih.2
  | confirm _ ih =>
    refine ⟨ih.1.snoc .confirm, ?_⟩
    intro v member
    have valid := (ih.1.preserves (empty_invariant _ _)).1.1
    simp only [History.candidates, History.afterConfirm, List.mem_singleton] at member
    rw [member]
    exact ih.2 _ valid.1
  | restart _ crash ih =>
    refine ⟨ih.1.snoc (.restart crash), ?_⟩
    cases crash <;> exact ih.2
  | compact _ pages copies outcome stable ih =>
    refine ⟨ih.1.snoc (.compact _ pages _ _ outcome stable), ?_⟩
    unfold activeImage selected
    split <;> rename_i h <;> rw [h]
    · exact ih.2
    · exact copied_backed copies _ _

theorem recover_maintained (run : Maintained depth name codec s image)
    (restart : Restart s kind disk next) (tail : Bytes) :
    Invariant depth name next ∧ Recent next.visible s.confirmed ∧
      (load codec (image.durable ++ tail) (image.roots next.visible.number)).map View.contents =
        some next.visible.view.contents := by
  obtain ⟨logical, backed⟩ := run.invariant
  obtain ⟨valid, floor, _⟩ := recover_after_run logical restart
  exact ⟨valid, floor, ((run.restart restart).invariant.2 next.visible valid.1.1).2 tail⟩

/-- The crash may cut the write inside a length field, encoded body, or CRC. -/
theorem recover_splice (run : Maintained depth name codec s image)
    (start cut : Nat) (page : DiskPage)
    (fits : start + (frame codec page).length ≤ image.durable.length)
    (free : Free codec s image (fun i => start ≤ i ∧ i < start + (frame codec page).length))
    (restart : Restart s kind disk next) (tail : Bytes) :
    Recent next.visible s.confirmed ∧
      (load codec (splice image.durable start ((frame codec page).take cut) ++ tail)
        (image.roots next.visible.number)).map View.contents = some next.visible.view.contents :=
  (recover_maintained (run.overwrite free (splice_torn _ _ _ cut fits)) restart tail).2

/-- An in-place replacement at any free offset has the same write witness
    as appending at that offset and retaining the unused suffix. -/
theorem splice_leaf (codec : Codec) (file : Bytes) (start first : Nat) (rows : List Row)
    (ok : writePage codec (file.take start) first (.leaf rows) = some (written, link)) :
    Stored codec (splice file start (frame codec (.leaf rows))) link (.leaf rows) := by
  have result := Stored.leaf (codec := codec) (link := link) (file.take start) written
    (file.drop (start + (frame codec (.leaf rows)).length)) first rows ok
  unfold writePage at ok
  split at ok
  · cases ok; exact result
  · contradiction

theorem splice_branch (codec : Codec) (file : Bytes) (start first : Nat) (xs : List Placed)
    (children : ∀ c ∈ xs, Stored codec (file.take start) c.1 c.2)
    (ok : writePage codec (file.take start) first (branchRecord xs) = some (written, link)) :
    Stored codec (splice file start (frame codec (branchRecord xs))) link (branchTree xs) := by
  have result := Stored.branch (file.take start) written
    (file.drop (start + (frame codec (branchRecord xs)).length)) first xs children ok
  unfold writePage at ok
  split at ok
  · cases ok; exact result
  · contradiction

/-- Only the switched layout needs a completed copy. Before the switch the
    staging file may be missing, torn at any byte, or still being synced. -/
theorem recover_compacting (run : Maintained depth name codec s image)
    (pages : s.pages = some file)
    (crash : CompactCrash file (packedFile depth s file) cut disk)
    (fresh : Image)
    (synced : disk.active = .compacted → Copies codec fresh.roots s.candidates [] fresh.durable)
    (candidate : v ∈ s.candidates) (tail : Bytes) :
    let physical := activeImage image fresh disk.active
    let survivor := layoutVersion depth s file v disk.active
    let base := selected depth s file disk.active
    ∃ next, Restart base .power ⟨some survivor.view.manifest, disk.activeFile⟩ next ∧
      Invariant depth name next ∧ Recent next.visible s.confirmed ∧
      next.visible.view.contents = v.view.contents ∧
      (load codec (physical.durable ++ tail) (physical.roots next.visible.number)).map
        View.contents = some v.view.contents := by
  obtain ⟨logical, old⟩ := run.invariant
  obtain ⟨next, restart, valid, visible, floor, _, same⟩ :=
    restart_compact_disk logical pages crash candidate
  refine ⟨next, restart, valid, floor, same, ?_⟩
  rw [visible]
  cases h : disk.active with
  | old => exact (old v candidate).2 tail
  | compacted => exact ((synced h).spec.2 v candidate).2 tail

/-- A smaller replacement can occupy a hole without shifting any later offset.
    The resulting tree is available for a subsequent synced rename. -/
theorem stage_reused (run : Maintained depth name codec s image)
    (start : Nat) (replacement : Bytes)
    (fits : start + replacement.length ≤ image.durable.length)
    (free : Free codec s image (fun i => start ≤ i ∧ i < start + replacement.length))
    (stored : Stored codec (splice image.durable start replacement) link tree)
    (limit : image.durable.length ≤ maxId)
    (op : Operation depth name s (s.afterRename txn v)) (encoded : v.tree = some tree) :
    Maintained depth name codec (s.afterRename txn v)
      (publish s image v (splice image.durable start replacement) (some link)) := by
  have torn := splice_torn image.durable replacement start replacement.length fits
  rw [List.take_length] at torn
  let after := splice image.durable start replacement
  let staged : Image := { image with durable := after }
  have step : Maintained depth name codec s staged := run.overwrite free torn
  have write : WrittenTree codec (staged.durable ++ []) v.tree after (some link) := by
    rw [encoded]
    change WrittenTree codec (after ++ []) _ _ _
    rw [List.append_nil]
    have witness : WrittenTree codec after (some tree) (after ++ []) (some link) :=
      .shared [] (by rw [List.append_nil]; exact stored)
        (by rw [List.append_nil, show after.length = _ from torn.length]; exact limit)
    simpa using witness
  exact step.rename op write

-- A previously published leaf follows a hole. Reuse can tear anywhere in
-- that hole. Moving the leaf to byte zero then removes the whole gap.
theorem relocate_leaf_example (codec : Codec) (rows : List Row) (first : Nat)
    (gap : Bytes) (nonempty : 0 < gap.length)
    (ok : writePage codec [] first (.leaf rows) = some (fresh, link)) :
    let record := frame codec (.leaf rows)
    fresh.length < (gap ++ record).length ∧
    (∀ damaged : Bytes, damaged.length = gap.length →
      readFrame codec (damaged ++ record) gap.length = some (.leaf rows)) ∧
    reopenTree codec fresh fresh.length link = some (.leaf rows) := by
  have stored := Stored.leaf (codec := codec) (link := link) [] fresh [] first rows ok
  rw [List.append_nil] at stored
  unfold writePage at ok
  split at ok
  next checks =>
    cases ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at checks
    refine ⟨by simp [nonempty], ?_, ?_⟩
    · intro damaged size
      rw [← size]
      simpa using frame_local codec (.leaf rows) damaged [] checks.1.2
    · simpa using reopen_written stored [] (by simpa using checks.2)
  next => contradiction

end PersistCollections.BPlusTree.Cow.Physical
