import ByteWrite

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.TypedGraph.StrategyWrites
open PersistCollections PersistCollections.BPlusTree.Cow
open PersistCollectionsProofKernel.ByteWrite
open RepeatedRecoveryCTL RecoveryCTL RecoveryCTL.Mode
open scoped Classical
noncomputable section

def raw (xs : ByteWrite.Bytes) : Physical.Bytes := xs.map fun x => UInt8.ofNat x.val

/-- The only evidence required from the writer is its actual execution. -/
structure Run (bs : List Buffer) where
  flush : Bool
  events : Events
  success : Bool
  rest : Events
  out : ByteWrite.Bytes
  exec : drain flush events [] bs = .ok (success,rest,out)

variable {bs : List Buffer}

theorem total (bs : List Buffer) (flush : Bool) (events : Events) :
    ∃ r : Run bs, r.events = events ∧ r.flush = flush := by
  obtain ⟨s,e,o,h,_⟩ := blocks flush events [] bs
  exact ⟨⟨flush,events,s,e,o,h⟩,rfl,rfl⟩

theorem bytes (r : Run bs) :
    (r.success = true → r.flush = true ∧ raw r.out = raw (payload bs)) ∧
    ∃ tail, raw r.out ++ tail = raw (payload bs) := by
  obtain ⟨s,e,o,h,eq⟩ := blocks r.flush r.events [] bs
  rw [r.exec] at h
  simp only [Aeneas.Std.Result.ok.injEq,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  simp only [List.nil_append] at eq
  cases h : r.success
  · simp [h] at eq
    obtain ⟨tail,t⟩ := eq
    exact ⟨by simp,raw tail,by simp [← t,raw]⟩
  · simp [h] at eq
    exact ⟨fun _ => ⟨eq.1,by rw [eq.2]⟩,[],by simp [eq.2]⟩

variable {W P V A : Type} {w : W} {p : P} {last : Version A}
def Safe (e : Engine W P V A) (x : W) (phase : P) (v : V) (floor : Version A) :=
  AG e (x,phase,running) (guarantee e floor) ∧
  (e.protocol x).good phase v ∧ Above (e.result x v) floor ∧
  Trace e (x,phase,recovered v) floor

theorem bridge (e : Engine W P V A) (tr : Trace e (w,p,running) last)
    (v : V) (mem : v ∈ (e.protocol w).outcomes p) : Safe e w p v last := by
  have crash := crashTrace e tr
  have good := (restartSafe e crash).2 v mem
  exact ⟨repeated e _ _ tr,good.1,good.2,restartTrace e crash v mem⟩

theorem step (e : Engine W P V A) (tr : Trace e (w,p,running) last) (q : P)
    (mem : q ∈ (e.protocol w).phases) (a : (e.protocol w).advance p = some q)
    (unconfirmed : ¬e.confirmed q) : Trace e (w,q,running) last := by
  have hp := ((RecoveryCTL.member _ _ _).mp (RepeatedRecoveryCTL.invariant e tr).1).1
  have edge := canAdvance _ _ _ hp mem a
  simpa [ack,unconfirmed] using Trace.more tr (.localEdge edge)


/-- A clean WAL append starts at the verified end of the previous frame.
    A crash may persist any prefix of the newly accepted bytes. -/
def classify (size : Nat) (xs : Physical.Bytes) : Wal.Disk :=
  if xs.length < 12 then (if xs.isEmpty then .prior else .torn)
  else if xs.length < 12 + size then .torn else .full

def phase (r : Run bs) : Wal.Phase :=
  if (raw r.out).length < (raw (payload bs)).length then .writing else .pending

theorem wal {a : Wal.Input} {floor}
    (tr : Trace Log.engine (a,Wal.Phase.writing,running) floor)
    (r : Run bs) (header body : Physical.Bytes)
    (encoded : raw (payload bs) = header ++ body) (width : header.length = 12)
    (keep : Nat) :
    let xs := (raw r.out).take keep
    let d := classify body.length xs
    (d = .full → xs = header ++ body) ∧ Safe Log.engine a (phase r) d floor := by
  intro xs d
  obtain ⟨tail,h⟩ := (bytes r).2
  rw [encoded] at h
  have len := congrArg List.length h
  simp only [List.length_append,width] at len
  have lx : xs.length = min keep (raw r.out).length := List.length_take
  constructor
  · intro full
    have enough : 12 + body.length ≤ xs.length := by
      unfold d classify at full
      split_ifs at full; omega
    rw [← h,show tail = [] from List.length_eq_zero_iff.mp (by omega),List.append_nil]
    exact List.take_of_length_le (by omega)
  · unfold phase
    rw [encoded,List.length_append,width]
    split
    · apply bridge _ tr
      change d ∈ Wal.cuts .writing
      have short : xs.length < 12 + body.length := by omega
      simp [d,classify,short,Wal.cuts]
      split_ifs <;> simp <;> grind
    · have pending := step Log.engine tr Wal.Phase.pending
        (by simp [Log.engine,Wal.protocol]) rfl (by simp [Log.engine])
      apply bridge _ pending
      change d ∈ Wal.cuts .pending
      unfold d classify
      split_ifs <;> simp [Wal.cuts]

/-- Private snapshot bytes can only reach the public name after a
    successful drain, file sync and rename. The directory may still revert. -/
theorem snapshot {a : Snapshot.Window} {floor}
    (tr : Trace Snapshot.engine (a,Snap.Phase.writing,running) floor)
    (r : Run bs) (renamed kept : Bool)
    (encoded : raw (payload bs) = a.input.codec.encode a.input.fresh) :
    let publish := r.success && renamed
    let cut : Persistence.Cut := if publish then .renamed kept else .writing
    let publicBytes := if publish && kept then raw r.out else a.input.codec.encode a.input.old
    publicBytes = (Persistence.files a.input.codec a.input.old a.input.fresh a.input.written cut).1 ∧
    Safe Snapshot.engine a (if publish then Snap.Phase.rename else .writing) cut floor := by
  intro publish cut publicBytes
  by_cases yes : publish = true
  · have done := (bytes r).1 (Bool.and_eq_true _ _ |>.mp yes).1
    have sync := step Snapshot.engine tr Snap.Phase.synced
      (by simp [Snapshot.engine,Snap.protocol]) rfl (by simp [Snapshot.engine])
    have rename := step Snapshot.engine sync Snap.Phase.rename
      (by simp [Snapshot.engine,Snap.protocol]) rfl (by simp [Snapshot.engine])
    constructor
    · cases kept <;> simp [publicBytes,cut,yes,done.2,encoded,Persistence.files]
    · simp only [cut,yes,ite_true]
      apply bridge _ rename
      cases kept <;> simp [Snapshot.engine,Snap.protocol,Snap.cuts]
  · simp only [publicBytes,cut,yes,Bool.and_eq_true]
    exact ⟨rfl,bridge _ tr _ (by simp [Snapshot.engine,Snap.protocol,Snap.cuts])⟩


open Physical (load splice Free splice_torn torn_backed)

/-- An append can be torn anywhere, including inside the length field.
    All candidate roots, not just the most recently confirmed one, survive. -/
theorem cowAppend {a : CowCTL.Window} {floor}
    (tr : Trace Tree.engine (a,CowCTL.Phase.writing,running) floor)
    (r : Run bs) (keep : Nat) (v : Generation) (hv : v ∈ a.base.candidates) :
    Safe Tree.engine a CowCTL.Phase.writing v floor ∧
    (load a.codec (a.image.durable ++ (raw r.out).take keep)
      (a.image.roots v.number)).map View.contents = some v.view.contents := by
  have safe := bridge Tree.engine tr v hv
  exact ⟨safe,(CowCTL.safe a .writing v hv).2.2 _⟩

/-- Reuse can overwrite a hole in the middle of a file. Bound the actual
    affected bytes by the reservation for the intended frame. -/
theorem cowReuse {a : CowCTL.Window} {floor}
    (tr : Trace Tree.engine (a,CowCTL.Phase.writing,running) floor)
    (r : Run bs) (start keep : Nat)
    (fits : start + (raw (payload bs)).length ≤ a.image.durable.length)
    (free : Free a.codec a.base a.image
      (fun i => start ≤ i ∧ i < start + (raw (payload bs)).length))
    (v : Generation) (hv : v ∈ a.base.candidates) :
    Safe Tree.engine a CowCTL.Phase.writing v floor ∧
    (load a.codec (splice a.image.durable start ((raw r.out).take keep))
      (a.image.roots v.number)).map View.contents = some v.view.contents := by
  obtain ⟨tail,eq⟩ := (bytes r).2
  have le : start + (raw r.out).length ≤ a.image.durable.length := by
    rw [← eq,List.length_append] at fits
    omega
  have torn := splice_torn a.image.durable (raw r.out) start keep le
  have kept := torn_backed a.prior.invariant.2 free
    (after := splice a.image.durable start ((raw r.out).take keep))
    ⟨torn.length,fun i h => torn.outside i (by rw [← eq,List.length_append] at h; omega)⟩
  refine ⟨bridge _ tr v hv,?_⟩
  simpa using (kept v hv).2 []

/-- Successful WAL sync acknowledges the new version, even if the next
    operation crashes immediately. A failed barrier stays pending. -/
theorem walSync {a : Wal.Input} {floor}
    (tr : Trace Log.engine (a,Wal.Phase.writing,running) floor)
    (r : Run bs) (success : r.success = true) :
    raw r.out = raw (payload bs) ∧
    Safe Log.engine a Wal.Phase.synced Wal.Disk.full (Log.fresh a) := by
  have pending := step Log.engine tr Wal.Phase.pending
    (by simp [Log.engine,Wal.protocol]) rfl (by simp [Log.engine])
  have synced := confirmTrace Log.engine pending (q := Wal.Phase.synced)
    (by simp [Log.engine,Wal.protocol]) rfl (by simp [Log.engine])
  exact ⟨((bytes r).1 success).2,bridge _ synced _ (by simp [Log.engine,Wal.protocol,Wal.cuts])⟩


/-- With all barriers completed the crash floor advances to the new snapshot. -/
theorem snapshotConfirmed {a : Snapshot.Window} {floor}
    (tr : Trace Snapshot.engine (a,Snap.Phase.writing,running) floor)
    (r : Run bs) (success : r.success = true)
    (encoded : raw (payload bs) = a.input.codec.encode a.input.fresh) :
    raw r.out = a.input.codec.encode a.input.fresh ∧
    Safe Snapshot.engine a Snap.Phase.confirmed Persistence.Cut.directorySynced (Snapshot.fresh a) := by
  have sync := step Snapshot.engine tr Snap.Phase.synced
    (by simp [Snapshot.engine,Snap.protocol]) rfl (by simp [Snapshot.engine])
  have rename := step Snapshot.engine sync Snap.Phase.rename
    (by simp [Snapshot.engine,Snap.protocol]) rfl (by simp [Snapshot.engine])
  have finish := confirmTrace Snapshot.engine rename (q := Snap.Phase.confirmed)
    (by simp [Snapshot.engine,Snap.protocol]) rfl (by simp [Snapshot.engine])
  have eq : Snapshot.engine.bound a Snap.Phase.confirmed = Snapshot.fresh a := by simp [Snapshot.engine,Snapshot.floor]
  rw [eq] at finish
  exact ⟨((bytes r).1 success).2.trans encoded,
    bridge _ finish Persistence.Cut.directorySynced (by simp [Snapshot.engine,Snap.protocol,Snap.cuts])⟩

/-- For an append window, match the drained bytes to the existing
    WrittenTree witness before considering either root after rename. -/
theorem cowPublish {a : CowCTL.Window} {floor}
    (tr : Trace Tree.engine (a,CowCTL.Phase.writing,running) floor)
    (r : Run bs) (success : r.success = true)
    (layout : a.image.durable ++ a.orphan ++ raw (payload bs) = a.file) :
    a.image.durable ++ a.orphan ++ raw r.out = a.file ∧
    (∀ v ∈ (CowCTL.hist a .renamed).candidates, Safe Tree.engine a .renamed v floor) ∧
    (∀ v ∈ (CowCTL.hist a .confirmed).candidates,
      Safe Tree.engine a .confirmed v (Tree.floor a .confirmed)) := by
  have mem : ∀ q, q ∈ (Tree.engine.protocol a).phases := by
    intro q; cases q <;> simp [Tree.engine,RecoveryCTL.cow,CowCTL.phases]
  have written := step Tree.engine tr .written (mem _) rfl (by simp [Tree.engine])
  have synced := step Tree.engine written .synced (mem _) rfl (by simp [Tree.engine])
  have renamed := step Tree.engine synced .renamed (mem _) rfl (by simp [Tree.engine])
  have finish := confirmTrace Tree.engine renamed (q := .confirmed) (mem _) rfl (by simp [Tree.engine])
  exact ⟨by rw [((bytes r).1 success).2,layout],
    fun v h => bridge _ renamed v h,fun v h => bridge _ finish v h⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.TypedGraph.StrategyWrites
