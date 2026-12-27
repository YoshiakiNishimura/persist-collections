import ReplicaManifestVote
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

def readFull {m : Manifest} {g : Replication.Group Manifest m} (vote : Concrete g)
    (head : Word) (diff : Bool) (d : Storage) : Result (Option Data) := do
  let info ← loadManifest vote d.observed
  match info with
  | none => ok none
  | some (hdr,rs) =>
    if h : hdr.headers.length < 2^UScalarTy.Usize.numBits then do
      let valid ← replica.replay_count (UScalar.ofNatCore hdr.headers.length h) diff
      if valid then do
        let blocks ← readParts head d.five d.crc rs
        match blocks with
        | none => ok none
        | some bs => checkedFold d.crc hdr bs
      else ok none
    else ok none

theorem fullRead {diff head s os rs} {d : Storage} (writer : Writer diff head s os)
    (run : writeEdits d 0 os (entries s) = some rs)
    (live : SurvivingEdits d 0 os (entries s))
    {g : Replication.Group Manifest (fullPlan d.crc s os)} (v : Concrete g) :
    readFull v head diff d = readChain (summaryVote v (planSummary writer d.crc)) head
        d.five diff d.crc rs ∧ readFull v head diff d = ok (some (raw s.current.val)) := by
  have eq : readFull v head diff d = readChain (summaryVote v (planSummary writer d.crc))
      head d.five diff d.crc rs := by
    simp only [readFull,(votedRecords writer run v).1,bind_ok,readChain,ReplicaVote.readSpec]
    rfl
  obtain ⟨hist,_,files⟩ := chainSlots writer run live
  exact ⟨eq,eq.trans (readTimeline hist (emittedParts files) _)⟩

open ReplicaName ReplicaNamespace ReplicaAdapter ReplicaPipeline

theorem manifestRestart {c q w p last} (h : History c q (w,p,running) last)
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
        (rows : List ReplicaSize.Row) (inner : Payload → Option Manifest)
        (d : Storage) (rs : List Part) (decode : Data → Option Replication.Bundle),
      raw pre.val = name target → result ≠ .Rejected →
      rows.length = (width five).val → inner (raw body.val) = some (fullPlan d.crc s os) →
      d.five = five → writeEdits d 0 os (entries s) = some rs →
      SurvivingEdits d 0 os (entries s) →
      decode (raw s.current.val) = some (bundle w n attrs side) →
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
  obtain ⟨scan,target,listed,newest,id,_⟩ := wholeRestart h prior x fresh kept removed items order five uniform attrs
  refine ⟨scan,target,listed,newest,id,?_⟩
  intro diff s _ os writer f pre body attempt other result rows inner d rs decode
    named visible configured headers policy run live codec
  subst five
  obtain ⟨a,enc,derive⟩ := commitGroup f pre body d.five attempt other result rows configured visible inner headers
  refine ⟨a,enc,?_⟩
  intro trailer publish budget
  obtain ⟨len,g,m,size,slots,env,decoder,wid,sz,io,actual,voted⟩ := derive publish budget
  rw [named] at env decoder
  obtain ⟨o,ps,orig,edits,replay,_⟩ := chainRead writer run live (summaryVote m (planSummary writer d.crc))
  have good := StrategyWrites.bridge engine (erase h) side (Replication.allowed p kept)
  have media : MigrationCTL.decode (bundle w n attrs side).media = some v.value := good.2.1.1
  have number : (bundle w n attrs side).generation = target.1.val := by
    rw [id]; unfold side chosen; split <;> simp [bundle]
  refine ⟨g,m,len,size,slots,_,env,decoder,wid.trans (uniform target listed).symm,sz,io,actual,
    voted,(votedRecords writer run m).1,(fullRead writer run live m).2,rfl,
    ⟨o,ps,orig,edits,replay⟩,?_,good.2.1.2.1,good.2.2.1,(restartSafety h kept).2⟩
  simp [decoded,codec,number,media]
  rfl

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
