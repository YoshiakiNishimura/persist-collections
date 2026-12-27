import ReplicaPageCTL

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage ReplicaName ReplicaNamespace
open scoped Classical
noncomputable section
open ByteWrite (Events)
open ReplicaAdapter ReplicaPipeline
open Adaptive.TypedGraph
open ReplicationUnits (Data Edit Votes)
open ReplicationUnits (literal header)

/-- Each write uses the extracted slot loop. Do not silently truncate either list. -/
def writeEdits (d : Storage) : Nat → List Word → List Edit → Option (List Part)
  | _, [], [] => some []
  | i, o::os, e::es => do
    let r ← writeRecord d i o e.body
    let rs ← writeEdits d (i+1) os es
    return r::rs
  | _, _, _ => none

def SurvivingEdits (d : Storage) : Nat → List Word → List Edit → Prop
  | i, o::os, e::es => Survives d i o e.body ∧ SurvivingEdits d (i+1) os es
  | _, _, _ => True

theorem writeShape {d : Storage} {i os es rs} (run : writeEdits d i os es = some rs) :
    rs.length = es.length ∧ rs.map Part.origin = os := by
  induction es generalizing i os rs with
  | nil =>
    cases os <;> simp [writeEdits] at run
    subst rs
    simp
  | cons e es ih =>
    cases os with
    | nil => simp [writeEdits] at run
    | cons o os =>
      simp only [writeEdits,Option.bind_eq_bind,Option.bind_eq_some_iff,
        pure,Option.some.injEq] at run
      obtain ⟨r,recRun,tail,rest,rfl⟩ := run
      obtain ⟨length,origins⟩ := ih rest
      have orig : r.origin = o := by
        unfold writeRecord at recRun
        split_ifs at recRun
        simp [record] at recRun
        rw [← recRun.2]
      simp [length,origins,orig]

theorem editFiles {d : Storage} {i os es rs} (run : writeEdits d i os es = some rs)
    (live : SurvivingEdits d i os es) : Files d.five d.crc i rs es := by
  induction es generalizing i os rs with
  | nil =>
    cases os <;> simp [writeEdits] at run
    subst rs
    exact .nil
  | cons e es ih =>
    cases os with
    | nil => simp [writeEdits] at run
    | cons o os =>
      simp only [writeEdits,Option.bind_eq_bind,Option.bind_eq_some_iff,
        pure,Option.some.injEq] at run
      obtain ⟨r,recRun,tail,rest,rfl⟩ := run
      have allowed : restrictedWrite d i o e.body = some r := by
        rw [restrictedWrite,ite_eq_left live.1,recRun]
      obtain ⟨idx,b,slots,as,k,limit,pos,body,row,config,trace,budget⟩ :=
        localContract d _ _ _ _ allowed
      subst i
      subst r
      have eq : e = ⟨e.left,e.right,raw b.val⟩ := by rw [body]
      have files := ih rest live.2
      exact eq.symm ▸ (Files.cons o idx b e.left e.right slots limit config trace budget files)

theorem chainSlots {diff head s os rs} {d : Storage} (writer : Writer diff head s os)
    (run : writeEdits d 0 os (entries s) = some rs)
    (live : SurvivingEdits d 0 os (entries s)) :
    Timeline diff s ∧ Writer diff head s (rs.map Part.origin) ∧
    Emissions head d.five d.crc 0 rs (entries s) := by
  have h : Writer diff head s (rs.map Part.origin) := by rw [(writeShape run).2]; exact writer
  exact ⟨(writerInvariant writer).1,h,chainEmissions h (editFiles run live)⟩

open Planner.Folding (source)

theorem chainRead {diff head s os rs} {d : Storage} (writer : Writer diff head s os)
    (run : writeEdits d 0 os (entries s) = some rs)
    (live : SurvivingEdits d 0 os (entries s))
    {g : Replication.Group Summary (summary d.crc s)} (manifest : Concrete g) :
    ∃ (prior : Word) (ps : List Patch),
      prior :: ps.map Patch.origin = os ∧ ps.map projected = s.edits ∧
      replica.replay_edits source (ReplicaStorage.adapter (fun _ _ _ _ => true))
        (ps.map ReplicaStorage.encode) s.base prior head = ok (true,s.current) ∧
      ∀ allow b, replica.replay_edits source (ReplicaStorage.adapter allow)
        (ps.map ReplicaStorage.encode) s.base prior head = ok (true,b) →
        finalCheck d.crc b (summary d.crc s).total (summary d.crc s).sum = ok true ∧
        readChain manifest head d.five diff d.crc rs = ok (some (raw b.val)) := by
  obtain ⟨_,ordered,files⟩ := chainSlots writer run live
  obtain ⟨prior,ps,orig,rest⟩ := writerRead ordered files manifest
  exact ⟨prior,ps,orig.trans (writeShape run).2,rest⟩

open Adaptive.TypedGraph.AdaptiveReplication
open PersistCollections RepeatedRecoveryCTL RecoveryCTL.Mode
open MigrationCTL (Side engine)
open Replication (chosen bundle)
theorem chainRestart {c q w p last} (h : History c q (w,p,running) last)
    {n} {xs : List Gen} (prior : Live n xs) (x : Gen) (fresh : x.1.val = n+1)
    (kept removed : Bool) (items : List (Name (Bool × UnitKind)))
    (order : (cut xs x n p kept removed).Perm (publicEntries items))
    (five : Bool) (uniform : ∀ y ∈ publicEntries items, y.2.1 = five)
    (attrs : Side → Payload) :
    let ys := publicEntries items
    let side := chosen p kept
    let v := MigrationCTL.version w side
    inspect Prod.fst none [] items = ok (some ys) ∧
    ∃ target ∈ ys, replica.newest source ys = ok (some target) ∧
      target.1.val = (if Replication.visible p kept then n+1 else n) ∧
      ∀ (diff : Bool) (s : ChainImage), target.2.2 = (if diff then .diff else .log) →
      ∀ (os : List Word), Writer diff target.1 s os →
      ∀ (f : PairDigest) (pre body : Buffer) (attempt : Nat → Attempt)
        (other : replica.Barrier → Bool) (result : replica.Outcome)
        (rows : List ReplicaSize.Row) (inner : Payload → Option Summary)
        (d : Storage) (rs : List Part) (decode : Data → Option Replication.Bundle),
      raw pre.val = name target → result ≠ .Rejected →
      rows.length = (width five).val → inner (raw body.val) = some (summary d.crc s) →
      d.five = five → writeEdits d 0 os (entries s) = some rs →
      SurvivingEdits d 0 os (entries s) →
      decode (raw s.current.val) = some (bundle w n attrs side) →
      ∃ a, replica.seal_trailer pairAdapter f pre body = ok a ∧
        let trailer := Array.to_slice a
        replica.publish (barriers other (fun i => completed (attempt i) pre body trailer))
          () five = ok (result,()) →
        2 * faults (fun i => output (attempt i) pre body trailer) 0 rows < rows.length →
        ∃ (g : Replication.Group Summary (summary d.crc s)) (m : Concrete g)
          (len : Word) (size : Size) (slots : Slots) (out : Option Data),
          g.envelope = wire f (name target) (raw body.val) ∧
          g.decode = dec f (name target) inner ∧ m.five = target.2.1 ∧
          len.val = size.val ∧ slots.val = rows.map (ReplicaSize.gated len) ∧
          m.slots = exactSlots size slots ∧
          readChain m target.1 five diff d.crc rs = ok out ∧ out = some (raw s.current.val) ∧
          (∃ (prior : Word) (ps : List Patch),
            prior :: ps.map Patch.origin = os ∧ ps.map projected = s.edits ∧
            replica.replay_edits source (ReplicaStorage.adapter (fun _ _ _ _ => true))
              (ps.map ReplicaStorage.encode) s.base prior target.1 = ok (true,s.current)) ∧
          decoded decode target.1.val v.number out = some (attrs side,v) ∧
          v.value.Valid ∧ Above v last ∧ AG engine (w,p,recovered side) (guarantee engine last) := by
  intro ys side v
  obtain ⟨scan,target,listed,newest,id,restart⟩ :=
    historyRestart h prior x fresh kept removed items order five uniform attrs
  refine ⟨scan,target,listed,newest,id,?_⟩
  intro diff s layout os writer f pre body attempt other result rows inner d rs decode
    named visible configured headers policy run live codec
  obtain ⟨hist,_,files⟩ := chainSlots writer run live
  subst five
  obtain ⟨a,enc,derive⟩ := restart diff s layout hist f pre body attempt other result rows
    inner d.crc rs decode named visible configured headers files codec
  refine ⟨a,enc,?_⟩
  intro trailer publish budget
  obtain ⟨g,m,len,size,slots,out,env,dec,mode,sz,io,exactSlots,read,val,post⟩ := derive publish budget
  obtain ⟨o,ps,orig,edits,replay,_⟩ := chainRead writer run live m
  exact ⟨g,m,len,size,slots,out,env,dec,mode,sz,io,exactSlots,read,val,
    ⟨o,ps,orig,edits,replay⟩,post⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
