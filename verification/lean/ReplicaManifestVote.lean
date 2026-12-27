import ReplicaPosition
namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage
open Adaptive.TypedGraph
open ReplicationUnits (Edit Data literal header)
open Planner.Folding (source)
open scoped Classical
noncomputable section

structure Descriptor where
  origin : Word
  length : Nat
  crc : UInt32
  left : Nat
  right : Nat

structure Manifest where
  length : Size
  crc : UInt32
  parts : List Descriptor

def describe (crc : Checksum) (o : Word) (e : Edit) : Descriptor :=
  ⟨o,e.body.length,crc e.body,e.left,e.right⟩

def fullPlan (crc : Checksum) (s : ChainImage) (os : List Word) : Manifest :=
  ⟨s.current.len,crc (raw s.current.val),List.zipWith (describe crc) os (entries s)⟩

def summarize (m : Manifest) : Summary :=
  ⟨m.parts.map (fun e => (e.left,e.right)),m.length,m.crc⟩

def observeParts (observed : Nat → Slots) : Nat → List Descriptor → Option (List Part)
  | _, [] => some []
  | i, x::xs => do
    let index ← typedSize i
    let len ← typedSize x.length
    let tail ← observeParts observed (i+1) xs
    return ⟨x.origin,index,len,x.crc,observed i⟩::tail

theorem descriptorHeaders (crc : Checksum) (os : List Word) (es : List Edit)
    (size : os.length = es.length) :
    (List.zipWith (describe crc) os es).map (fun e => (e.left,e.right)) = es.map header := by
  induction es generalizing os with
  | nil => simp
  | cons e es ih =>
    cases os with
    | nil => simp at size
    | cons o os =>
      rw [List.zipWith_cons_cons,List.map_cons,List.map_cons,ih os (by simpa using size)]
      rfl

theorem planSummary {diff head s os} (writer : Writer diff head s os) (crc : Checksum) :
    summarize (fullPlan crc s os) = summary crc s := by
  simp [summarize,fullPlan,descriptorHeaders _ _ _ (writerInvariant writer).2.1,summary]

theorem observedRecord {d : Storage} {n o x r} (run : writeRecord d n o x = some r) :
    ∃ i len : Size, typedSize n = some i ∧ typedSize x.length = some len ∧
      r = ⟨o,i,len,d.crc x,d.observed n⟩ := by
  unfold writeRecord at run
  split at run
  next hn =>
    split at run
    next hx =>
      simp only at run
      split at run
      next =>
        let i : Size := UScalar.ofNatCore n hn
        let b := asBlock x hx
        have size : b.len.val = x.length := by simp [b,asBlock]
        refine ⟨i,b.len,sizeInverse i,?_,?_⟩
        · rw [← size,sizeInverse]
        · rw [← Option.some.inj run,record,asBlockRaw]
      next => contradiction
    next => contradiction
  next => contradiction

theorem observeWritten {d : Storage} {i os es rs} (run : writeEdits d i os es = some rs) :
    observeParts d.observed i (List.zipWith (describe d.crc) os es) = some rs := by
  induction es generalizing i os rs with
  | nil =>
    cases os <;> simp [writeEdits] at run
    subst rs
    rfl
  | cons e es ih =>
    cases os with
    | nil => simp [writeEdits] at run
    | cons o os =>
      simp only [writeEdits,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
      obtain ⟨r,recRun,tail,rest,rfl⟩ := run
      obtain ⟨idx,len,pos,size,row⟩ := observedRecord recRun
      simp [observeParts,describe,pos,size,ih rest,row]

def summaryGroup {m : Manifest} (g : Replication.Group Manifest m)
    {s : Summary} (eq : summarize m = s) : Replication.Group Summary s where
  k := g.k
  slots := g.slots
  envelope := g.envelope
  decode bytes := (g.decode bytes).map summarize
  width := g.width
  budget := g.budget
  checked := by simp [g.checked,eq]

def summaryVote {m : Manifest} {g : Replication.Group Manifest m}
    (v : Concrete g) {s : Summary} (eq : summarize m = s) : Concrete (summaryGroup g eq) :=
  ⟨v.slots,v.five,v.values,v.size⟩

theorem sameVote {m : Manifest} {g : Replication.Group Manifest m}
    (v : Concrete g) {s : Summary} (eq : summarize m = s) :
    (summaryVote v eq).slots = v.slots ∧ (summaryVote v eq).five = v.five ∧
    ReplicaVote.read (summaryVote v eq) = ok (some s) ∧
    ReplicaVote.read v = ok (some m) :=
  ⟨rfl,rfl,ReplicaVote.readSpec _,ReplicaVote.readSpec _⟩

def loadManifest {m : Manifest} {g : Replication.Group Manifest m}
    (v : Concrete g) (observed : Nat → Slots) : Result (Option (Summary × List Part)) := do
  let vote ← ReplicaVote.read v
  ok (vote.bind fun plan => (observeParts observed 0 plan.parts).map fun rs => (summarize plan,rs))

theorem votedRecords {diff head s os rs} {d : Storage} (writer : Writer diff head s os)
    (run : writeEdits d 0 os (entries s) = some rs)
    {g : Replication.Group Manifest (fullPlan d.crc s os)} (v : Concrete g) :
    loadManifest v d.observed = ok (some (summary d.crc s,rs)) ∧
    (fullPlan d.crc s os).parts.map Descriptor.origin = rs.map Part.origin := by
  have read : observeParts d.observed 0 (fullPlan d.crc s os).parts = some rs := observeWritten run
  refine ⟨by simp [loadManifest,ReplicaVote.readSpec,read,planSummary writer],?_⟩
  rw [(writeShape run).2]
  have size := (writerInvariant writer).2.1
  unfold fullPlan
  generalize entries s = es at size ⊢
  clear read run writer v g
  induction es generalizing os with
  | nil => cases os <;> simp_all
  | cons e es ih =>
    cases os with
    | nil => simp at size
    | cons o os =>
      simp only [List.zipWith_cons_cons,List.map_cons]
      exact congrArg (List.cons o) (ih (by simpa using size))

theorem votedEmission {diff head s os rs} {d : Storage} (writer : Writer diff head s os)
    (run : writeEdits d 0 os (entries s) = some rs)
    (live : SurvivingEdits d 0 os (entries s))
    {g : Replication.Group Manifest (fullPlan d.crc s os)} (v : Concrete g)
    (fresh : Word) (inc : head.val < fresh.val) (next : Buffer)
    (limit : next.val.length ≤ vecLimit) (dest : Storage) :
    ∃ plan prior t xs, ReplicaVote.read v = ok (some plan) ∧
      observeParts d.observed 0 plan.parts = some rs ∧
      readPrior (summaryVote v (planSummary writer d.crc)) head d rs = ok (some prior) ∧
      prior.headers.length = prior.blocks.length ∧ prior.blocks.length = rs.length ∧
      advance diff s next = ok (some t) ∧
      typedStage diff prior.headers prior.blocks prior.current next = ok (some xs) ∧
      let targets := origins fresh (entries s) os (entries t)
      let sink := editSink (positional dest fresh (retained prior) (plan.parts.map Descriptor.origin))
      Writer diff fresh t targets ∧
      replica.emit_edits source sink xs [] =
        replica.emit_edits source (editSink (recordEdit dest targets)) xs [] ∧
      ∀ rows, replica.emit_edits source sink xs [] = ok (.Ok (),rows) ↔
        writeEdits dest 0 targets (entries t) = some rows := by
  obtain ⟨_,orig⟩ := votedRecords writer run v
  obtain ⟨prior,t,xs,read,counts,length,adv,stage,post⟩ :=
    positionalEmission writer run live (summaryVote v (planSummary writer d.crc)) fresh inc next limit dest
  refine ⟨_,prior,t,xs,ReplicaVote.readSpec _,observeWritten run,read,counts,length,adv,stage,?_⟩
  rw [orig]
  exact post

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
