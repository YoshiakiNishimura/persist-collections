import CowCompact

namespace PersistCollections.BPlusTree.Cow

/-- The logical witness is independent of the file layout and reader fuel. -/
def Represents (v : View) (r : Root) : Prop :=
  v.tree = r.link.map Prod.snd ∧ r.Exact ∧ (State.mk r.rows v.manifest.nextId).Valid

def Invariant (depth : Nat) (codec : String) (s : History) : Prop :=
  s.Valid depth codec ∧ ∀ v ∈ s.candidates, ∃ r, Represents v.view r

theorem empty_invariant (depth : Nat) (codec : String) :
    Invariant depth codec (initial codec) := by
  refine ⟨initial_valid depth codec, ?_⟩
  intro v hv
  have eq : v = (initial codec).confirmed := by simpa [initial, History.candidates] using hv
  subst v
  exact ⟨⟨0, none⟩, rfl, by simp [Root.Exact], empty_valid⟩

def Allocation (edit : Edit) (old new : Nat) : Prop :=
  match edit with
  | .insert row => row.id = old ∧ new = old + 1 ∧ new ≤ maxId
  | .delete _ => new = old

private theorem rows_ordered (r : Root) (h : r.Exact) : orderedRows r.rows := by
  rcases r with ⟨d, link⟩
  cases link with
  | none => exact List.Pairwise.nil
  | some c => exact flatten_ordered d c.2 (exact_valid d c (h c (by simp)))

/-- Successful edits derive the new invariant from the old logical root and
    the allocation rule. The staged image must encode the computed tree. -/
theorem edit_preserves (old new : View) (r next : Root) (edit : Edit)
    (prior : Represents old r) (updated : updateRoot edit r = some next)
    (allocation : Allocation edit old.manifest.nextId new.manifest.nextId)
    (encoded : new.tree = next.link.map Prod.snd) : Represents new next := by
  obtain ⟨exactNext, membership⟩ := updateRoot_spec edit r next prior.2.1 updated
  obtain ⟨positive, bounded, _, bounds⟩ := prior.2.2
  change 1 ≤ old.manifest.nextId at positive
  change old.manifest.nextId ≤ maxId at bounded
  change ∀ row ∈ r.rows, 1 ≤ row.id ∧ row.id < old.manifest.nextId at bounds
  refine ⟨encoded, exactNext, ?_, ?_, rows_ordered next exactNext, ?_⟩
  · change 1 ≤ new.manifest.nextId
    cases edit <;> simp only [Allocation] at allocation <;> omega
  · change new.manifest.nextId ≤ maxId
    cases edit <;> simp only [Allocation] at allocation <;> omega
  · intro row member
    have hit := (membership row).mp member
    change 1 ≤ row.id ∧ row.id < new.manifest.nextId
    cases edit with
    | insert added =>
      simp only [Allocation] at allocation
      rcases hit with existing | eq
      · have := bounds row existing
        omega
      · subst row
        omega
    | delete id =>
      change new.manifest.nextId = old.manifest.nextId at allocation
      rw [allocation]
      exact bounds row hit.1

/-- Generation comparisons ignore physical offsets changed by compaction. -/
def Recent (v floor : Generation) : Prop :=
  floor.number ≤ v.number ∧ (floor.number = v.number → v.view.contents = floor.view.contents)

private theorem recent_trans (ab : Recent a b) (bc : Recent b c) : Recent a c := by
  obtain ⟨x, hx⟩ := ab
  obtain ⟨y, hy⟩ := bc
  exact ⟨by omega, fun eq => (hx (by omega)).trans (hy (by omega))⟩

private theorem recent_of_floor (h : a.AtLeast b) : Recent a b :=
  ⟨h.1, fun eq => congrArg View.contents (h.2 eq)⟩

/-- Recover the durable base of the selected layout. Unpublished tails
    are ignored, as in the ordinary restart model. -/
def selected (depth : Nat) (s : History) (file : PageFile) : Layout → History
  | .old => s
  | .compacted => compactHistory depth s file

/-- Only live records and this attempt's fresh append may be published.
    Bytes from an abandoned overwrite or orphan tail need a new write plan. -/
def AppendPlan (depth : Nat) (s : History) (txn : Transaction) : Prop :=
  txn.newRoot.endPos = txn.synced.length ∧
  ∀ addr ∈ markManifest depth txn.synced txn.newRoot,
    addr ∈ liveAddresses depth s (s.pages.getD []) ∨
      ((s.pages.getD []).length + txn.orphanTail.length ≤ addr ∧ addr < txn.synced.length)

inductive Operation (depth : Nat) (codec : String) (s : History) : History → Prop where
  | edit (txn : Transaction) (new : View) (r next : Root) (change : Edit)
      (parent : txn.oldRoot = s.visible.view.manifest)
      (base : txn.before = s.pages) (manifest : txn.newRoot = new.manifest)
      (plan : AppendPlan depth s txn)
      (ready : reopen depth codec ⟨some txn.newRoot, some txn.synced⟩ = some new)
      (prior : Represents s.visible.view r) (updated : updateRoot change r = some next)
      (allocation : Allocation change s.visible.view.manifest.nextId new.manifest.nextId)
      (encoded : new.tree = next.link.map Prod.snd) :
      Operation depth codec s (s.afterRename txn new)
  | reused (txn : Transaction) (new : View) (r next : Root) (change : Edit)
      (publication : Reuse depth codec s (s.afterRename txn new))
      (prior : Represents s.visible.view r) (updated : updateRoot change r = some next)
      (allocation : Allocation change s.visible.view.manifest.nextId new.manifest.nextId)
      (encoded : new.tree = next.link.map Prod.snd) :
      Operation depth codec s (s.afterRename txn new)
  | append (pages : Option PageFile) (kept : Extends s.pages pages) :
      Operation depth codec s { s with pages := pages }
  | confirm : Operation depth codec s s.afterConfirm
  | restart (recovery : Restart s kind disk next) : Operation depth codec s next
  | reclaim (action : Reclaim depth s next) : Operation depth codec s next
  | overwrite (reserved : Reservation depth s file targets)
      (image : ReclaimImage targets file after) :
      Operation depth codec s { s with pages := some after }
  | compact (file : PageFile) (pages : s.pages = some file)
      (cut : CompactCut) (disk : CompactDisk)
      (outcome : CompactCrash file (packedFile depth s file) cut disk) :
      cut ≠ .renamed → Operation depth codec s (selected depth s file disk.active)

theorem Operation.preserves (op : Operation depth codec s next)
    (inv : Invariant depth codec s) :
    Invariant depth codec next ∧ Recent next.confirmed s.confirmed := by
  have self : Recent s.confirmed s.confirmed := ⟨Nat.le_refl _, fun _ => rfl⟩
  cases op with
  | edit txn new r newRoot change parent base manifest plan ready prior updated allocation encoded =>
    have step : Step depth codec s (s.afterRename txn new) :=
      .rename s txn new base parent manifest ready
    refine ⟨⟨(step.preserves inv.1).1, ?_⟩, self⟩
    intro v member
    change v ∈ s.candidates ++ [⟨s.nextGeneration, new⟩] at member
    rcases List.mem_append.mp member with old | fresh
    · exact inv.2 v old
    · have eq := List.mem_singleton.mp fresh
      subst v
      exact ⟨newRoot, edit_preserves _ _ _ _ _ prior updated allocation encoded⟩
  | reused txn new r newRoot change publication prior updated allocation encoded =>
    refine ⟨⟨(publication.preserves inv.1).1, ?_⟩, self⟩
    intro v member
    change v ∈ s.candidates ++ [⟨s.nextGeneration, new⟩] at member
    rcases List.mem_append.mp member with old | fresh
    · exact inv.2 v old
    · have eq := List.mem_singleton.mp fresh
      subst v
      exact ⟨newRoot, edit_preserves _ _ _ _ _ prior updated allocation encoded⟩
  | append pages kept =>
    have step : Step depth codec s { s with pages := pages } := .pagesOnly s pages kept
    exact ⟨⟨(step.preserves inv.1).1, inv.2⟩, self⟩
  | confirm =>
    have step : Step depth codec s s.afterConfirm := .confirm s
    obtain ⟨valid, floor⟩ := step.preserves inv.1
    refine ⟨⟨valid, ?_⟩, recent_of_floor floor⟩
    intro v member
    have eq : v = s.visible := by simpa [History.candidates, History.afterConfirm] using member
    subst v
    exact inv.2 s.visible inv.1.1
  | restart recovery =>
    have step : Step depth codec s next := .restart _ _ _ _ recovery
    refine ⟨⟨(step.preserves inv.1).1, ?_⟩, recent_of_floor (step.preserves inv.1).2⟩
    cases recovery <;> exact inv.2
  | reclaim action =>
    obtain ⟨valid, floor⟩ := action.preserves inv.1
    refine ⟨⟨valid, ?_⟩, by rw [floor]; exact self⟩
    cases action
    exact inv.2
  | overwrite reserved image => exact ⟨⟨reserved.preserves image inv.1, inv.2⟩, self⟩
  | compact file pages cut disk outcome stable =>
    cases disk.active with
    | old => exact ⟨inv, self⟩
    | compacted =>
      refine ⟨⟨compact_history_valid depth codec s file pages inv.1, ?_⟩,
        ⟨Nat.le_refl _, fun _ => rfl⟩⟩
      intro v member
      change v ∈ s.candidates.map (movedGeneration depth s file) at member
      obtain ⟨source, hc, rfl⟩ := List.mem_map.mp member
      exact inv.2 source hc

inductive Run (depth : Nat) (codec : String) : History → History → Prop where
  | nil (s : History) : Run depth codec s s
  | snoc : Run depth codec start mid → Operation depth codec mid last → Run depth codec start last

theorem Run.preserves (run : Run depth codec start last) (inv : Invariant depth codec start) :
    Invariant depth codec last ∧ Recent last.confirmed start.confirmed := by
  induction run with
  | nil => exact ⟨inv, Nat.le_refl _, fun _ => rfl⟩
  | snoc _ step ih =>
    obtain ⟨valid, floor⟩ := step.preserves ih.1
    exact ⟨valid, recent_trans floor ih.2⟩

theorem recover_after_run (run : Run depth codec (initial codec) s)
    (restart : Restart s kind disk next) :
    Invariant depth codec next ∧ Recent next.visible s.confirmed ∧
      reopen depth codec disk = some next.visible.view ∧ ∃ r, Represents next.visible.view r := by
  have valid := (run.preserves (empty_invariant depth codec)).1
  have after := ((Operation.restart restart).preserves valid).1
  obtain ⟨v, _, floor, _, eq, read⟩ :=
    restart_after_trace depth codec (Trace.nil s) valid.1 restart
  refine ⟨after, ?_, ?_, after.2 next.visible after.1.1⟩
  · rw [eq]; exact recent_of_floor floor
  · rw [eq]; exact read

/-- Completed publication requires the placement and source checks of CowReuse.
    Interrupted writes use the separate overwrite transition. -/
theorem Run.publish_reused (run : Run depth codec start s)
    (writes : SlotWrites) (append : List DiskPage) (new : View)
    (reserved : Reservation depth s file (writes.map Prod.fst))
    (placement : ReusePlacement file writes append)
    (sources : ReuseSources depth s file writes append new.manifest)
    (endMatches : new.manifest.endPos =
      (reuseTransaction s file writes append new.manifest).synced.length)
    (ready : reopen depth codec ⟨some new.manifest,
      some (reuseTransaction s file writes append new.manifest).synced⟩ = some new)
    (prior : Represents s.visible.view r) (updated : updateRoot change r = some next)
    (allocation : Allocation change s.visible.view.manifest.nextId new.manifest.nextId)
    (encoded : new.tree = next.link.map Prod.snd) :
    Run depth codec start
      (s.afterRename (reuseTransaction s file writes append new.manifest) new) := by
  exact run.snoc (.reused (reuseTransaction s file writes append new.manifest)
    new r next change (.published append new reserved placement sources endMatches ready)
    prior updated allocation encoded)

theorem compact_after_run (run : Run depth codec (initial codec) s)
    (pages : s.pages = some file)
    (crash : CompactCrash file (packedFile depth s file) cut disk)
    (candidate : v ∈ s.candidates) :
    Invariant depth codec (selected depth s file disk.active) ∧
      Recent v s.confirmed ∧
      (openCandidate depth codec s file disk v).map View.contents = some v.view.contents := by
  have valid := (run.preserves (empty_invariant depth codec)).1
  obtain ⟨floor, read⟩ := restart_during_compaction depth codec s file pages valid.1 crash v candidate
  refine ⟨?_, recent_of_floor floor, read⟩
  cases disk.active with
  | old => exact valid
  | compacted =>
    refine ⟨compact_history_valid depth codec s file pages valid.1, ?_⟩
    intro moved member
    change moved ∈ s.candidates.map (movedGeneration depth s file) at member
    obtain ⟨source, hc, rfl⟩ := List.mem_map.mp member
    exact valid.2 source hc

def CompactDisk.activeFile (disk : CompactDisk) : Option PageFile :=
  match disk.active with
  | .old => disk.oldFile
  | .compacted => disk.newFile

def layoutVersion (depth : Nat) (s : History) (file : PageFile) (v : Generation) :
    Layout → Generation
  | .old => v
  | .compacted => movedGeneration depth s file v

/-- At every cut, including an unconfirmed rename, the actual surviving
    file supports a power restart. This observation alone cannot resume writes. -/
theorem restart_compact_disk (run : Run depth codec (initial codec) s)
    (pages : s.pages = some file)
    (crash : CompactCrash file (packedFile depth s file) cut disk)
    (candidate : v ∈ s.candidates) :
    let base := selected depth s file disk.active
    let survivor := layoutVersion depth s file v disk.active
    let image : Disk := ⟨some survivor.view.manifest, disk.activeFile⟩
    ∃ next, Restart base .power image next ∧ Invariant depth codec next ∧
      next.visible = survivor ∧ Recent next.visible s.confirmed ∧
      reopen depth codec image = some next.visible.view ∧
      next.visible.view.contents = v.view.contents := by
  obtain ⟨valid, recent, _⟩ := compact_after_run run pages crash candidate
  have kept : Extends (selected depth s file disk.active).pages disk.activeFile := by
    cases crash with
    | copying _ _ h | fileSynced _ _ h | catalogSynced _ _ h _ | renameOld _ _ h _ =>
      simpa only [selected, CompactDisk.activeFile, pages] using h
    | renameNew _ _ _ h | directorySynced _ _ _ h | oldRemoved _ _ h => exact h
  let base := selected depth s file disk.active
  let survivor := layoutVersion depth s file v disk.active
  have member : survivor ∈ base.candidates := by
    unfold survivor base
    cases disk.active with
    | old => exact candidate
    | compacted =>
      change movedGeneration depth s file v ∈ s.candidates.map (movedGeneration depth s file)
      exact List.mem_map.mpr ⟨v, candidate, rfl⟩
  have restart : Restart base .power ⟨some survivor.view.manifest, disk.activeFile⟩
      (base.afterPower survivor) := .power _ _ member kept
  have same : survivor.view.contents = v.view.contents := by
    unfold survivor
    cases disk.active <;> rfl
  have number : survivor.number = v.number := by
    unfold survivor
    cases disk.active <;> rfl
  refine ⟨_, restart, ((Operation.restart restart).preserves valid).1, rfl, ?_,
    reopen_prefix depth codec _ _ _ _ kept (valid.1.2 survivor member).2.2, same⟩
  change Recent survivor s.confirmed
  unfold Recent
  rw [number, same]
  exact recent

-- A concrete insert, confirmation and delete can all be followed by recovery.
private def row : Row := ⟨1, "first"⟩
private def inserted : View := ⟨⟨1, "json", 2, 1, some (1, 0)⟩, some (.leaf [row])⟩
private def removed : View := ⟨⟨1, "json", 2, 1, none⟩, none⟩
private def firstWrite : Transaction :=
  ⟨emptyManifest "json", inserted.manifest, none, [], [.leaf [row]]⟩
private def saved := ((initial "json").afterRename firstWrite inserted).afterConfirm
private def deletion : Transaction :=
  ⟨inserted.manifest, removed.manifest, saved.pages, [], []⟩

private theorem deletedRun : Run 1 "json" (initial "json") (saved.afterRename deletion removed) := by
  let emptyRoot : Root := ⟨0, none⟩
  let one : Root := ⟨1, some (leafLink [row])⟩
  have prior : Represents (initial "json").visible.view emptyRoot :=
    ⟨rfl, by simp [emptyRoot, Root.Exact], empty_valid⟩
  have insert : Operation 1 "json" (initial "json")
      ((initial "json").afterRename firstWrite inserted) :=
    .edit firstWrite inserted emptyRoot one (.insert row) rfl rfl rfl
      (by unfold AppendPlan; decide) rfl prior rfl
      ⟨rfl, rfl, by decide⟩ rfl
  have oneValid : Represents inserted one :=
    edit_preserves _ _ _ _ (.insert row) prior rfl ⟨rfl, rfl, by decide⟩ rfl
  have remove : Operation 1 "json" saved (saved.afterRename deletion removed) :=
    .edit deletion removed one emptyRoot (.delete 1) rfl rfl rfl
      (by unfold AppendPlan; decide) rfl oneValid rfl rfl rfl
  exact (((Run.nil _).snoc insert).snoc .confirm).snoc remove

-- Confirm deletion, reclaim its leaf, reuse slot zero, compact, and reboot.
example :
    let live := (saved.afterRename deletion removed).afterConfirm
    let free := { live with pages := some [none] }
    let added : Row := ⟨2, "second"⟩
    let new : View := ⟨⟨1, "json", 3, 1, some (2, 0)⟩, some (.leaf [added])⟩
    let txn := reuseTransaction free [none] [(0, .leaf [added])] [] new.manifest
    let pending := free.afterRename txn new
    let packed := compactHistory 1 pending txn.synced
    Run 1 "json" (initial "json") (packed.afterPower packed.visible) := by
  intro live free added new txn pending packed
  have confirmed : Run 1 "json" (initial "json") live := deletedRun.snoc .confirm
  have cleared : Run 1 "json" (initial "json") free :=
    confirmed.snoc (.reclaim (reclaim_all 1 live [some (.leaf [row])] rfl))
  let emptyRoot : Root := ⟨0, none⟩
  let singleton : Root := ⟨1, some (leafLink [added])⟩
  have prior : Represents free.visible.view emptyRoot :=
    ⟨rfl, by simp [emptyRoot, Root.Exact], by
      change (State.mk [] 2).Valid
      simp [State.Valid, maxId]⟩
  have published : Run 1 "json" (initial "json") pending := by
    apply cleared.publish_reused (file := [none]) (change := .insert added)
      (r := emptyRoot) (next := singleton) [(0, .leaf [added])] [] new
    · refine ⟨rfl, by decide, ?_⟩
      intro a ha
      have eq : a = 0 := by simpa using ha
      subst a
      exact ⟨rfl, by change 0 ∉ ([] : List Address); simp⟩
    · simp [ReusePlacement, pointsBackward]
    · intro addr marked
      change addr ∈ [0] at marked
      exact Or.inr (Or.inl marked)
    · rfl
    · rfl
    · exact prior
    · rfl
    · exact ⟨rfl, rfl, by decide⟩
    · rfl
  have switched : Run 1 "json" (initial "json") packed :=
    published.snoc (.compact txn.synced rfl .directorySynced
      ⟨.compacted, some txn.synced, packed.pages⟩
      (.directorySynced _ _ ⟨[], rfl⟩ ⟨[], rfl⟩) (by intro h; cases h))
  exact switched.snoc (.restart (.power packed.visible packed.pages
    (switched.preserves (empty_invariant _ _)).1.1.1 ⟨[], rfl⟩))

end PersistCollections.BPlusTree.Cow
