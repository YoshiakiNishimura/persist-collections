import ReplicaDerived
namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage
open Adaptive.TypedGraph
open ReplicationUnits (Edit Data literal header)
open Planner.Folding (source)
open scoped Classical
noncomputable section
open Adaptive.TypedGraph.AdaptiveReplication
open PersistCollections RepeatedRecoveryCTL RecoveryCTL.Mode
open MigrationCTL (Side engine)
open Replication (chosen bundle)
open ReplicaName ReplicaNamespace ReplicaAdapter ReplicaPipeline

def WrittenTrace (d : Storage) (fresh : Word) (s : ChainImage) (os : List Word) : Prop :=
  ∃ (live : Nat → Prop) (b : Blocks live d.five) (prior : PriorImage)
    (old : List Word) (xs : List DiskEdit) (start final : Staging) (fs : Inodes),
    xs.map toEdit = entries s ∧ originsAt fresh prior old 0 xs = os ∧
    PartSteps b.toPartPaths d fresh prior old 0 xs start final ∧
    fs.stored = final.bytes ∧
    InitialReads (d := d) b start.bytes fresh prior old 0 xs ∧
    (∀ j, j < xs.length → (d.observed j).val = resolveParts (d := d) fs b final j) ∧
    2 * fs.bad.length < (width d.five).val

theorem traceFacts {d fresh s os} (trace : WrittenTrace d fresh s os) :
    ∃ rs, writeEdits d 0 os (entries s) = some rs ∧ SurvivingEdits d 0 os (entries s) := by
  obtain ⟨live,b,prior,old,xs,start,final,fs,items,orig,steps,stored,reads,observed,budget⟩ := trace
  obtain ⟨l,installed⟩ := assemble steps stored (fun _ _ => rfl) reads
    (fun j _ hi => observed j (by simpa using hi)) budget
  have writes : ∀ {n ys st}, PartSteps b.toPartPaths d fresh prior old n ys st final →
      ∃ rs, writeEdits d n (originsAt fresh prior old n ys) (ys.map toEdit) = some rs := by
    intro n ys st run
    clear steps stored observed
    induction run with
    | nil => exact ⟨[],rfl⟩
    | @cons k x tail u v w hn hx one rest ih =>
      obtain ⟨rs,eq⟩ := ih
      have slots := (slotSuccess (d.attempts k) (partFrame fresh prior old k x hn hx) d.five).mpr
        (fun j hj => orderedAccepted one rfl (j := j) (by omega) (by simpa using hj))
      unfold partFrame at slots
      simp only [originsAt,List.map_cons,writeEdits,writeRecord,dite_eq_left hn,dite_eq_left hx,
        ite_eq_left slots,eq]
      exact ⟨_,rfl⟩
  obtain ⟨rs,run⟩ := writes steps
  rw [orig,items] at run installed
  exact ⟨rs,run,maskLive l.mask (inodeCover installed) run⟩

def UpdatedTrace (diff : Bool) (d : Storage) (fresh : Word) (s : ChainImage)
    (os : List Word) : Prop :=
  ∃ (head : Word) (prior : ChainImage) (old : List Word) (next : Buffer), Writer diff head prior old ∧ head.val < fresh.val ∧
    next.val.length ≤ vecLimit ∧ advance diff prior next = ok (some s) ∧
    os = origins fresh (entries prior) old (entries s) ∧ WrittenTrace d fresh s os

theorem traceManifestCTL {c q w p last} (h : History c q (w,p,running) last)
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
      ∀ (os : List Word),
      ∀ (f : PairDigest) (pre body : Buffer) (attempt : Nat → Attempt)
        (other : replica.Barrier → Bool) (result : replica.Outcome)
        (rows : List ReplicaSize.Row) (inner : Payload → Option Manifest)
        (d : Storage) (decode : Data → Option Replication.Bundle),
      raw pre.val = name target → result ≠ .Rejected →
      rows.length = (width five).val → inner (raw body.val) = some (fullPlan d.crc s os) →
      d.five = five → UpdatedTrace diff d target.1 s os →
      decode (raw s.current.val) = some (bundle w n attrs side) →
      ∃ rs, writeEdits d 0 os (entries s) = some rs ∧
      ∃ a, replica.seal_trailer pairAdapter f pre body = ok a ∧
        let trailer := Array.to_slice a
        replica.publish (barriers other (fun i => completed (attempt i) pre body trailer))
          () five = ok (result,()) →
        2 * faults (fun i => output (attempt i) pre body trailer) 0 rows < rows.length →
        ∃ (g : Replication.Group Manifest (fullPlan d.crc s os)) (m : Concrete g)
          (len : Word) (size : Size) (slots : Slots) (out : Option Data),
          g.envelope = wire f (name target) (raw body.val) ∧
          g.decode = dec f (name target) inner ∧ m.five = target.2.1 ∧
          len.val = size.val ∧ slots.val = rows.map (ReplicaSize.gated len) ∧
          m.slots = exactSlots size slots ∧
          ReplicaVote.read m = ok (some (fullPlan d.crc s os)) ∧
          loadManifest m d.observed = ok (some (summary d.crc s,rs)) ∧
          readFull m target.1 diff d = ok out ∧ out = some (raw s.current.val) ∧
          (∃ (prior : Word) (ps : List Patch),
            prior :: ps.map Patch.origin = os ∧ ps.map projected = s.edits ∧
            replica.replay_edits source (ReplicaStorage.adapter (fun _ _ _ _ => true))
              (ps.map ReplicaStorage.encode) s.base prior target.1 = ok (true,s.current)) ∧
          decoded decode target.1.val v.number out = some (attrs side,v) ∧
          v.value.Valid ∧ Above v last ∧ AG engine (w,p,recovered side) (guarantee engine last) := by
  intro ys side v
  obtain ⟨scan,target,listed,newest,id,applyVote⟩ :=
    manifestRestart h prior x fresh kept removed items order five uniform attrs
  refine ⟨scan,target,listed,newest,id,?_⟩
  intro diff s kind os f pre body attempt other result rows inner d decode
    named visible configured headers policy update codec
  obtain ⟨head,image,old,next,priorWriter,inc,limit,adv,eq,trace⟩ := update
  have writer : Writer diff target.1 s os := eq.symm ▸ Writer.step priorWriter target.1 inc next limit adv
  obtain ⟨rs,run,survive⟩ := traceFacts trace
  exact ⟨rs,run,applyVote diff s kind os writer f pre body attempt other result rows inner d rs
    decode named visible configured headers policy run survive codec⟩

theorem decodedTrace {diff head image os rs} {old d : Storage} {live : Nat → Prop}
    (writer : Writer diff head image os)
    (run : writeEdits old 0 os (entries image) = some rs)
    (survive : SurvivingEdits old 0 os (entries image))
    {group : Replication.Group Summary (summary old.crc image)} (manifest : Concrete group)
    (fresh : Word) (inc : head.val < fresh.val) (next : Buffer)
    (limit : next.val.length ≤ vecLimit) :
    ∃ p t xs, readPrior manifest head old rs = ok (some p) ∧
      advance diff image next = ok (some t) ∧
      typedStage diff p.headers p.blocks p.current next = ok (some xs) ∧
      ∀ (b : Blocks live d.five) s u fs,
        PartSteps b.toPartPaths d fresh p (rs.map Part.origin) 0 xs s u →
        Inodes.stored fs = u.bytes →
        InitialReads (d := d) b s.bytes fresh p (rs.map Part.origin) 0 xs →
        (∀ j, j < xs.length → (d.observed j).val = resolveParts (d := d) fs b u j) →
        2 * fs.bad.length < (width d.five).val →
        UpdatedTrace diff d fresh t (origins fresh (entries image) os (entries t)) := by
  obtain ⟨p,read,headers,blocks,current⟩ := readPriorSpec writer run survive manifest
  obtain ⟨t,xs,adv,stage,items⟩ := writerSource writer p.headers p.blocks next headers blocks
  refine ⟨p,t,xs,read,adv,by rw [current,stage],?_⟩
  intro b s u fs steps stored reads observed budget
  refine ⟨head,image,os,next,writer,inc,limit,adv,rfl,live,b,p,rs.map Part.origin,
    xs,s,u,fs,items,?_,steps,stored,reads,observed,budget⟩
  have previous : retained p = entries image := by
    rw [retained,zipValues,headers,blocks,ReplicationUnits.combine]
  rw [(writeShape run).2,originsAtSpec _ _ _ (by rw [previous]; exact (writerInvariant writer).2.1.symm),
    previous,List.drop_zero,List.drop_zero,items]

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
