import ReplicaTargets
namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage
open Adaptive.TypedGraph
open ReplicationUnits (Edit Data literal header)
open Planner.Folding (source)
open scoped Classical
noncomputable section
open ReplicaAdapter ReplicaPipeline ReplicaName ReplicaNamespace

variable {live : Nat → Prop} {d : Storage}

def originsAt (fresh : Word) (p : PriorImage) (os : List Word) :
    Nat → List DiskEdit → List Word
  | _, [] => []
  | n,x::xs => guardedOrigin p os fresh n x :: originsAt fresh p os (n+1) xs

def InitialReads (b : Blocks live d.five) (initial : Nat → Item)
    (fresh : Word) (p : PriorImage) (os : List Word) : Nat → List DiskEdit → Prop
  | _, [] => True
  | n,x::xs =>
    (∀ hn hx j, j < (width d.five).val → (d.attempts n j).linked = true →
      boundedLoad (initial (b.old n j)) (partFrame fresh p os n x hn hx).len
        (d.attempts n j).loaded) ∧
    InitialReads b initial fresh p os (n+1) xs

theorem installedSuffix {fs} {l r : Layout fs d} {n os es}
    (eq : ∀ k, n ≤ k → l.ids k = r.ids k)
    (h : Installed l n os es) : Installed r n os es := by
  induction es generalizing os n with
  | nil => cases os <;> simp_all [Installed]
  | cons e es ih =>
    cases os with
    | nil => simp [Installed] at h
    | cons o os =>
      rw [Installed] at h ⊢
      rw [← eq n le_rfl]
      exact ⟨h.1,h.2.1,ih (fun k hk => eq k (by omega)) h.2.2⟩

theorem assemble {b : Blocks live d.five} {fresh p os n xs s u fs initial}
    (steps : PartSteps b.toPartPaths d fresh p os n xs s u)
    (stored : Inodes.stored fs = u.bytes)
    (stable : ∀ k, k < b.floor → s.bytes k = initial k)
    (reads : InitialReads (d := d) b initial fresh p os n xs)
    (observed : ∀ j, n ≤ j → j < n+xs.length →
      (d.observed j).val = resolveParts (d := d) fs b u j)
    (budget : 2 * fs.bad.length < (width d.five).val) :
    ∃ l : Layout fs d, Installed l n (originsAt fresh p os n xs) (xs.map toEdit) := by
  induction steps with
  | nil =>
    exact ⟨⟨fun _ => List.range (width d.five).val,fun _ => List.nodup_range,
      fun _ => List.length_range,budget⟩,trivial⟩
  | @cons n x xs s t u hn hx one rest ih =>
    rw [InitialReads] at reads
    have next : ∀ k, k < b.floor → t.bytes k = initial k := by
      intro k hk
      rw [freshOutside one (k := k) (fun j _ _ => by
        change k ≠ b.fresh n j
        rw [b.offsets]
        change k ≠ b.floor + 5*n + j
        omega)]
      exact stable k hk
    obtain ⟨tail,installed⟩ := ih stored next reads.2
      (fun j lo hi => observed j (by omega) (by simp; omega))
    obtain ⟨hist,placed,_⟩ := blockPlacement one rest stored (by
      intro j hj linked
      rw [stable _ (b.below n j hj)]
      exact reads.1 hn hx j hj linked)
    let ids := (b.alloc n).names (d.attempts n) (partFrame fresh p os n x hn hx)
    let row := (List.range (width d.five).val).map ids
    have distinct : row.Nodup := List.Nodup.map_on (fun i hi j hj =>
      linkUnique hist i j (List.mem_range.mp hi) (List.mem_range.mp hj)) List.nodup_range
    let l : Layout fs d := {
      ids := Function.update tail.ids n row
      distinct := by
        intro j
        by_cases eq : j = n
        · simpa [eq] using distinct
        · simpa [eq] using tail.distinct j
      size := by
        intro j
        by_cases eq : j = n
        · simp [eq,row]
        · simpa [eq] using tail.size j
      budget := budget }
    refine ⟨l,?_⟩
    rw [originsAt,List.map_cons,Installed]
    have head : l.ids n = row := by simp [l]
    rw [head]
    refine ⟨(observed n le_rfl (by simp)).trans (resolveBlock one rest fs),?_,
      installedSuffix (l := tail) (fun k hk => by simp [l,show k ≠ n by omega]) installed⟩
    intro i hi fit
    have eq : i = UScalar.ofNatCore n hn := UScalar.eq_of_val_eq hi
    subst i
    exact placed

theorem originsAtSpec (fresh : Word) (p : PriorImage) (os : List Word)
    (size : (retained p).length = os.length) (n : Nat) (xs : List DiskEdit) :
    originsAt fresh p os n xs =
      origins fresh ((retained p).drop n) (os.drop n) (xs.map toEdit) := by
  induction xs generalizing n with
  | nil => simp [originsAt,origins]
  | cons x xs ih =>
    rw [originsAt,guardOriginSpec,List.map_cons,atPosition _ _ _ size,ih]

theorem assembledRestart {b : Blocks live d.five} {fresh : Word} {p os} {xs : List DiskEdit} {s u : Staging} {fs}
    {diff head image t rows} {next : Buffer}
    (writer : Writer diff head image os)
    (prior : retained p = entries image)
    (inc : head.val < fresh.val) (limit : next.val.length ≤ vecLimit)
    (advanceRun : advance diff image next = ok (some t)) (items : xs.map toEdit = entries t)
    (exec : replica.emit_edits source (editSink (guardedStep d fresh p os)) xs [] =
      ok (.Ok (),rows))
    (steps : PartSteps b.toPartPaths d fresh p os 0 xs s u)
    (stored : Inodes.stored fs = u.bytes)
    (reads : InitialReads (d := d) b s.bytes fresh p os 0 xs)
    (observed : ∀ j, j < xs.length → (d.observed j).val = resolveParts (d := d) fs b u j)
    (budget : 2 * fs.bad.length < (width d.five).val)
    (pub : StagedPlan d.five (fullPlan d.crc t (origins fresh (entries image) os (entries t)))) :
    ∃ (g : Replication.Group Manifest (fullPlan d.crc t (origins fresh (entries image) os (entries t))))
      (v : Concrete g), v.five = d.five ∧ readFull v fresh diff d = ok (some (raw t.current.val)) := by
  obtain ⟨l,installed⟩ := assemble steps stored (fun _ _ => rfl) reads
    (fun j _ hi => observed j (by simpa using hi)) budget
  have size := (writerInvariant writer).2.1.symm
  rw [originsAtSpec fresh p os (by rw [prior]; exact size),prior,List.drop_zero,List.drop_zero,
    items] at installed
  have step := Writer.step writer fresh inc next limit advanceRun
  let targets := origins fresh (entries image) os (entries t)
  rw [guardedStepSpec,prior,emitEdits,positionSequence d fresh (entries image) os size
    xs [] targets (by simp [targets,items]),← emitEdits] at exec
  exact inodeRestart step ((emittedEdits step d xs items rows).mp exec) installed pub

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
