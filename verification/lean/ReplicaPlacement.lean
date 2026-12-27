import ReplicaLinks
namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage
open Adaptive.TypedGraph
open ReplicationUnits (Edit Data literal header)
open Planner.Folding (source)
open scoped Classical
noncomputable section
open ReplicaAdapter ReplicaPipeline ReplicaName ReplicaNamespace

structure Allocation (five : Bool) where
  old : Nat → Nat
  history : LinkHistory five old
  first : Nat
  above : ∀ j, j < (width five).val → old j < first

def Allocation.names {five} (a : Allocation five) (trace : Nat → FileAttempt) (frame : Buffer) :=
  pickId a.old (fun i => a.first + i) trace frame

def FileEffects (fs : Inodes) {five} (a : Allocation five) (trace : Nat → FileAttempt)
    (frame : Buffer) : Prop :=
  ∀ i, i < (width five).val →
    let t := trace i
    (t.linked = true → t.loaded = some frame.val →
      (fs.stored (a.old i)).map (fun v => v.val) = t.loaded) ∧
    (reuseLink t frame ≠ true → t.created = true → t.synced = true →
      ∀ rest out, writing.complete_loop ByteWrite.device (t.events,[]) frame = ok (true,rest,out) →
      (fs.stored (a.first+i)).map (fun v => v.val) = some out)

theorem placeSlots {fs five trace frame} (a : Allocation five)
    (run : replica.emit_slots (unitSink trace frame) () five = ok (.Ok (),()))
    (effects : FileEffects fs a trace frame) :
    LinkHistory five (a.names trace frame) ∧
    Placed fs trace frame 0 ((List.range (width five).val).map (a.names trace frame)) := by
  refine ⟨LinkHistory.step a.history run (fun i j _ _ _ _ => Nat.add_left_cancel)
    (fun i j _ hj _ => by have := a.above j hj; omega),?_⟩
  have one : ∀ i, i < (width five).val →
      emit (trace i) frame = ok ((fs.stored (a.names trace frame i)).map fun v => v.val) := by
    intro i hi
    have good := (slotSuccess _ _ _).mp run i (List.mem_range.mpr hi)
    rw [acceptedOutput _ _ good,Allocation.names,pickId]
    split
    next hit =>
      simp only [reuseLink,Bool.and_eq_true,decide_eq_true_eq] at hit
      rw [(effects i hi).1 hit.1 hit.2,hit.2]
    next miss =>
      obtain ⟨created,_,sync⟩ := fallbackCreate good miss
      obtain ⟨rest,out,exec,post⟩ := (ByteWrite.exactWrite (trace i).events [] frame).choose_spec
      have done : (ByteWrite.exactWrite (trace i).events [] frame).choose = true := by
        unfold acceptedSlot at good
        unfold reuseLink at miss
        split at good
        next h =>
          simp [h] at miss
          simp [miss,freshOK] at good
          tauto
        next => simp [freshOK] at good; tauto
      rw [done] at exec post
      rw [(effects i hi).2 miss created sync rest out exec]
      simp at post
      rw [post]
  suffices aux : ∀ n i, i+n ≤ (width five).val →
      Placed fs trace frame i ((List.range' i n).map (a.names trace frame)) by
    rw [List.range_eq_range']
    exact aux _ 0 (by omega)
  intro n
  induction n with
  | zero => intros; trivial
  | succ n ih =>
    intro i h
    rw [List.range'_succ,List.map_cons,Placed]
    exact ⟨one i (by omega),ih (i+1) (by omega)⟩

def Bindings (fs : Inodes) (d : Storage) (paths : Nat → Nat → Nat) :
    Nat → List Word → List Edit → Prop
  | _, [], [] => True
  | n, o::os, e::es =>
    (∃ (a : Allocation d.five) (i : Size) (_ : i.val = n) (hx : e.body.length ≤ vecLimit),
      let frame := asFrame o i e.body hx
      FileEffects fs a (d.attempts n) frame ∧
      paths n = a.names (d.attempts n) frame ∧
      (d.observed n).val = ((List.range (width d.five).val).map (paths n)).map fs.observed) ∧
    Bindings fs d paths (n+1) os es
  | _, _, _ => False

theorem bindRecords {fs d paths n os es rs}
    (bindings : Bindings fs d paths n os es) (run : writeEdits d n os es = some rs) :
    ∀ j, n ≤ j → j < n + es.length →
      LinkHistory d.five (paths j) ∧
      ∀ (e : Edit) o, es[j-n]? = some e → os[j-n]? = some o →
      (d.observed j).val = ((List.range (width d.five).val).map (paths j)).map fs.observed ∧
      ∀ i : Size, i.val = j → ∀ hx,
        Placed fs (d.attempts j) (asFrame o i e.body hx) 0
          ((List.range (width d.five).val).map (paths j)) := by
  induction es generalizing n os rs with
  | nil => intro j lo hi; simp at hi; omega
  | cons e es ih =>
    cases os with
    | nil => simp [Bindings] at bindings
    | cons o os =>
      rw [Bindings] at bindings
      obtain ⟨⟨a,i,eq,hx,effects,names,obs⟩,tail⟩ := bindings
      rw [writeEdits] at run
      cases one : writeRecord d n o e.body <;> simp [one] at run
      cases rest : writeEdits d (n+1) os es <;> simp [rest] at run
      intro j lo hi
      simp only [List.length_cons] at hi
      by_cases same : j = n
      · subst j
        unfold writeRecord at one
        split at one <;> try contradiction
        dsimp only at one
        split at one <;> try contradiction
        rename_i hn success
        have ie : i = UScalar.ofNatCore n hn := UScalar.eq_of_val_eq eq
        subst i
        obtain ⟨history,placed⟩ := placeSlots a success effects
        refine ⟨names.symm ▸ history,?_⟩
        intro x y ex oy
        simp at ex oy
        subst x y
        refine ⟨obs,?_⟩
        intro k hk lim
        have ke : k = UScalar.ofNatCore n hn := UScalar.eq_of_val_eq hk
        subst k
        rw [names]
        exact placed
      · have step := ih tail rest j (by omega) (by omega)
        rw [show j-n = (j-(n+1))+1 by omega]
        simpa using step

theorem placedInstall {fs d} (l : Layout fs d) {n os es}
    (lengths : os.length = es.length)
    (rows : ∀ j, n ≤ j → j < n + es.length →
      ∀ (e : Edit) o, es[j-n]? = some e → os[j-n]? = some o →
      (d.observed j).val = (l.ids j).map fs.observed ∧
      ∀ i : Size, i.val = j → ∀ hx,
        Placed fs (d.attempts j) (asFrame o i e.body hx) 0 (l.ids j)) :
    Installed l n os es := by
  induction es generalizing n os with
  | nil => cases os <;> simp_all [Installed]
  | cons e es ih =>
    cases os with
    | nil => simp at lengths
    | cons o os =>
      have first := rows n (by omega) (by simp) e o (by simp) (by simp)
      refine ⟨first.1,first.2,ih (by simpa using lengths) ?_⟩
      intro j lo hi
      have next := rows j (by omega) (by simp; omega)
      rw [show j-n = (j-(n+1))+1 by omega] at next
      simpa using next

theorem placementRestart {fs diff head s os d rs paths}
    (writer : Writer diff head s os) (out : writeEdits d 0 os (entries s) = some rs)
    (bindings : Bindings fs d paths 0 os (entries s))
    (budget : 2 * fs.bad.length < (width d.five).val)
    (pub : StagedPlan d.five (fullPlan d.crc s os)) :
    ∃ (g : Replication.Group Manifest (fullPlan d.crc s os)) (v : Concrete g),
      v.five = d.five ∧ readFull v head diff d = ok (some (raw s.current.val)) := by
  have bound := bindRecords bindings out
  let names := fun j => if j < (entries s).length then paths j else id
  have history : ∀ j, LinkHistory d.five (names j) := by
    intro j
    unfold names
    split
    next h => exact (bound j (by omega) (by omega)).1
    next => exact .base (fun _ _ _ _ eq => eq)
  apply linkedRestart (paths := names) (history := history) (budget := budget) writer out _ pub
  apply placedInstall _ (writerInvariant writer).2.1
  intro j lo hi
  simpa [linkedLayout,names,show j < (entries s).length by omega] using (bound j lo hi).2

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
