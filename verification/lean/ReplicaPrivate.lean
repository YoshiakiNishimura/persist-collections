import ReplicaStopCTL
namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage
open Adaptive.TypedGraph
open ReplicationUnits (Edit Data literal header)
open Planner.Folding (source)
open scoped Classical
noncomputable section
open ReplicaAdapter ReplicaPipeline ReplicaName ReplicaNamespace
open Adaptive.TypedGraph.AdaptiveReplication
open PersistCollections RepeatedRecoveryCTL RecoveryCTL.Mode
open MigrationCTL (Side engine)

inductive Target where
  | linked (id : Nat)
  | created (id : Nat)

structure Staging where
  names : Nat → Option Target
  bytes : Nat → Item

def beginStage (initial : Nat → Item) : Staging := ⟨fun _ => none, initial⟩

inductive PrivateRun (live : Nat → Prop) (initial : Nat → Item) : Staging → Prop where
  | start : PrivateRun live initial (beginStage initial)
  | link {s path id} (before : PrivateRun live initial s) (empty : s.names path = none) :
      PrivateRun live initial {s with names := Function.update s.names path (some (.linked id))}
  | remove {s path} (before : PrivateRun live initial s) :
      PrivateRun live initial {s with names := Function.update s.names path none}
  | create {s path id} (before : PrivateRun live initial s)
      (empty : s.names path = none) (fresh : ¬ live id) :
      PrivateRun live initial
        ⟨Function.update s.names path (some (.created id)), Function.update s.bytes id none⟩
  | write {s path id} (before : PrivateRun live initial s)
      (handle : s.names path = some (.created id)) (partialBytes : Item) :
      PrivateRun live initial {s with bytes := Function.update s.bytes id partialBytes}

theorem privateInvariant {live initial s} (run : PrivateRun live initial s) :
    (∀ path id, s.names path = some (.created id) → ¬ live id) ∧
    ∀ id, live id → s.bytes id = initial id := by
  induction run with
  | start => simp [beginStage]
  | @link s path id _ _ ih =>
    refine ⟨?_,ih.2⟩
    intro k i h
    by_cases eq : k = path
    · simp [eq] at h
    · exact ih.1 k i (by simpa [eq] using h)
  | @remove s path _ ih =>
    refine ⟨?_,ih.2⟩
    intro k i h
    by_cases eq : k = path
    · simp [eq] at h
    · exact ih.1 k i (by simpa [eq] using h)
  | @create s path id _ _ fresh ih =>
    constructor
    · intro k i h
      by_cases eq : k = path
      · simp [eq] at h
        exact h ▸ fresh
      · exact ih.1 k i (by simpa [eq] using h)
    · intro i hi
      have ne : i ≠ id := fun e => fresh (e ▸ hi)
      simpa [ne] using ih.2 i hi
  | @write s path id _ handle _ ih =>
    refine ⟨ih.1,?_⟩
    intro i hi
    have ne : i ≠ id := fun e => ih.1 path id handle (e ▸ hi)
    simpa [ne] using ih.2 i hi

def saved (bytes : Nat → Item) : Inodes := ⟨[],bytes,bytes,fun _ _ => rfl⟩

def AtRestart (initial : Nat → Item) {fs d} (l : Layout fs d) :
    Nat → List Word → List Edit → Prop
  | _, [], [] => True
  | n,o::os,e::es =>
    (d.observed n).val = (l.ids n).map fs.observed ∧
    (∀ i : Size, i.val = n → ∀ hx,
      Placed (saved initial) (d.attempts n) (asFrame o i e.body hx) 0 (l.ids n)) ∧
    AtRestart initial l (n+1) os es
  | _,_,_ => False

theorem transportPlaced {initial fs trace frame i ids}
    (same : ∀ k ∈ ids, Inodes.stored fs k = initial k)
    (h : Placed (saved initial) trace frame i ids) :
    Placed fs trace frame i ids := by
  induction ids generalizing i with
  | nil => trivial
  | cons k ids ih =>
    rw [Placed] at h ⊢
    rw [same k (by simp)]
    exact ⟨h.1,ih (fun j hj => same j (List.mem_cons_of_mem _ hj)) h.2⟩

theorem intactInstall {initial fs d n os es count} {l : Layout fs d}
    (intact : ∀ k, (∃ j < count, k ∈ l.ids j) → fs.stored k = initial k)
    (bound : n + es.length ≤ count) (source : AtRestart initial l n os es) :
    Installed l n os es := by
  induction es generalizing n os with
  | nil => cases os <;> simp_all [AtRestart,Installed]
  | cons e es ih =>
    cases os with
    | nil => simp [AtRestart] at source
    | cons o os =>
      rw [AtRestart] at source
      refine ⟨source.1,fun i hi hx => transportPlaced ?_ (source.2.1 i hi hx),ih (by simp at bound; omega) source.2.2⟩
      intro k hk
      exact intact k ⟨n,by simp at bound; omega,hk⟩

theorem privateInstall {initial s fs d n os es count} {l : Layout fs d}
    (run : PrivateRun (fun k => ∃ j < count, k ∈ l.ids j) initial s)
    (bound : n + es.length ≤ count) (disk : fs.stored = s.bytes) (source : AtRestart initial l n os es) :
    Installed l n os es := by
  apply intactInstall _ bound source
  rw [disk]
  exact (privateInvariant run).2

theorem privateFailureCTL {c q w last}
    (h : History c q (w,MigrationCTL.Phase.pinned,running) last)
    {diff head s os rs} {prior next : Storage}
    (writer : Writer diff head s os) (run : writeEdits prior 0 os (entries s) = some rs)
    {initial staging fs} {layout : Layout fs prior}
    (privateRun : PrivateRun (fun k => ∃ j < (entries s).length, k ∈ layout.ids j) initial staging)
    (disk : fs.stored = staging.bytes) (sourceRows : AtRestart initial layout 0 os (entries s))
    {g : Replication.Group Summary (summary prior.crc s)} (manifest : Concrete g)
    (attrs : Side → Data) (decode : Data → Option Replication.Bundle)
    (codec : decode (raw s.current.val) = some (Replication.bundle w head.val attrs .source))
    {fresh : Word} (inc : head.val < fresh.val) {b : Buffer} (limit : b.val.length ≤ vecLimit)
    (other : replica.Barrier → Bool) (slots : Nat → Bool) (kept : Bool) :
    ∃ p t xs, readPrior manifest head prior rs = ok (some p) ∧
      advance diff s b = ok (some t) ∧
      typedStage diff p.headers p.blocks p.current b = ok (some xs) ∧
      let targets := origins fresh (entries s) os (entries t)
      let v := MigrationCTL.version w .source
      ∀ out, replica.emit_edits source
        (editSink (guardedStep next fresh p (rs.map Part.origin))) xs [] = ok (.Err (),out) →
        FailedPosition next fresh p (rs.map Part.origin) xs out ∧
        replica.publish (barriers (editStage next targets t other) slots) () next.five =
          ok (.Rejected,()) ∧
        Replication.chosen MigrationCTL.Phase.pinned kept = .source ∧
        (∃ data, readChain manifest head prior.five diff prior.crc rs = ok data ∧
          decoded decode head.val v.number data = some (attrs .source,v)) ∧
        v.value.Valid ∧ Above v last ∧
        AG engine (w,MigrationCTL.Phase.pinned,recovered .source) (guarantee engine last) := by
  have installed := privateInstall privateRun (by simp) disk sourceRows
  have live := maskLive layout.mask (inodeCover installed) run
  exact guardedFailureCTL h writer run live manifest attrs decode codec inc limit other slots kept

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
