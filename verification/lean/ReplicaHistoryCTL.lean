import ReplicaPatchChain

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage ReplicaName ReplicaNamespace
open scoped Classical
noncomputable section
open ByteWrite (Events)
open ReplicaAdapter ReplicaPipeline
open Adaptive.TypedGraph
open Adaptive.TypedGraph.AdaptiveReplication
open PersistCollections RepeatedRecoveryCTL RecoveryCTL.Mode
open MigrationCTL (Side engine)
open Replication (chosen bundle)
open Planner.Folding (source)
open ReplicationUnits (Data Strategy Packed plan header)

structure Summary where
  headers : List (Nat × Nat)
  total : Size
  sum : UInt32

def summary (crc : Checksum) (s : ChainImage) : Summary :=
  ⟨(entries s).map header,s.current.len,crc (raw s.current.val)⟩

def checkedFold (crc : Checksum) (m : Summary) (bs : List Data) : Result (Option Data) :=
  let out := (List.zipWith ReplicationUnits.join m.headers bs).foldl ReplicationUnits.splice []
  if h : (out.map unpack).length ≤ Usize.max then do
    let valid ← finalCheck crc (Slice.from (out.map unpack) h) m.total m.sum
    ok (if valid then some out else none)
  else ok none

theorem foldTimeline {diff s} (hist : Timeline diff s) (crc : Checksum) :
    checkedFold crc (summary crc s) ((entries s).map ReplicationUnits.Edit.body) =
      ok (some (raw s.current.val)) := by
  unfold checkedFold
  simp only [summary,ReplicationUnits.combine,(timelineOk hist).1.2,unpackRaw]
  have fits : s.current.val.length ≤ Usize.max := s.current.property
  rw [dite_eq_left fits]
  have eq : Slice.from s.current.val fits = s.current := by ext; simp
  rw [eq,(finalCheckSpec _ _ _ _).mpr ⟨rfl,rfl⟩,bind_ok]
  rfl

def readChain {m : Summary} {g : Replication.Group Summary m} (manifest : Concrete g)
    (head : Word) (five diff : Bool) (crc : Checksum) (rs : List Part) : Result (Option Data) := do
  let info ← ReplicaVote.read manifest
  match info with
  | none => ok none
  | some hdr =>
    if h : hdr.headers.length < 2^UScalarTy.Usize.numBits then do
      let valid ← replica.replay_count (UScalar.ofNatCore hdr.headers.length h) diff
      if valid then do
        let blocks ← readParts head five crc rs
        match blocks with
        | none => ok none
        | some bs => checkedFold crc hdr bs
      else ok none
    else ok none

theorem readTimeline {diff s} (hist : Timeline diff s) {head five crc rs}
    (parts : Parts head five crc 0 rs (entries s))
    {g : Replication.Group Summary (summary crc s)} (manifest : Concrete g) :
    readChain manifest head five diff crc rs = ok (some (raw s.current.val)) := by
  obtain ⟨_,_,_,read,_⟩ := partGroups parts
  have limit := (timelineOk hist).1.1
  have bound : (summary crc s).headers.length < 2^UScalarTy.Usize.numBits := by
    simp only [summary,List.length_map]
    have small : 33 < 2^UScalarTy.Usize.numBits := by scalar_tac
    split at limit <;> omega
  have count := timelineCount hist (UScalar.ofNatCore _ bound) (by simp [summary,UScalar.ofNatCore_val_eq])
  simp only [readChain,ReplicaVote.readSpec,bind_ok,dite_eq_left bound,count,ite_true,read]
  exact foldTimeline hist crc
/-- The successful loop and the checked mathematical fold return the
    same bytes. The original readTimeline remains usable without this
    stronger claim about executable replay. -/
theorem readExtracted {diff s} (hist : Timeline diff s) {head five crc rs}
    (parts : Parts head five crc 0 rs (entries s))
    (fits : Fits (raw s.base.val) s.edits) (ordered : originChain head rs)
    {g : Replication.Group Summary (summary crc s)} (manifest : Concrete g) :
    ∃ (prior : Word) (ps : List Patch),
      prior :: ps.map Patch.origin = rs.map Part.origin ∧ ps.map projected = s.edits ∧
      replica.replay_edits source (ReplicaStorage.adapter (fun _ _ _ _ => true))
        (ps.map ReplicaStorage.encode) s.base prior head = ok (true,s.current) ∧
      ∀ allow b, replica.replay_edits source (ReplicaStorage.adapter allow)
        (ps.map ReplicaStorage.encode) s.base prior head = ok (true,b) →
        finalCheck crc b (summary crc s).total (summary crc s).sum = ok true ∧
        readChain manifest head five diff crc rs = ok (some (raw b.val)) := by
  obtain ⟨prior,ps,index,eq,run,safe⟩ := extractedHistory hist parts fits ordered
  refine ⟨prior,ps,index,eq,run,?_⟩
  intro allow b exec
  rw [safe allow b exec]
  exact ⟨(finalCheckSpec _ _ _ _).mpr ⟨rfl,rfl⟩,readTimeline hist parts manifest⟩


def decoded (decode : Data → Option Replication.Bundle) (generation rev : Nat)
    (bytes : Option Data) : Option (Data × Version PersistCollections.State) := do
  let b ← bytes.bind decode
  if b.generation = generation then
    return (b.metadata,⟨rev,← MigrationCTL.decode b.media⟩)
  else none

theorem historyRestart {c q w p last} (h : History c q (w,p,running) last)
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
      Timeline diff s →
      ∀ (f : PairDigest) (pre body : Buffer) (attempt : Nat → Attempt)
        (other : replica.Barrier → Bool) (result : replica.Outcome)
        (rows : List ReplicaSize.Row) (inner : Payload → Option Summary)
        (crc : Checksum) (rs : List Part) (decode : Data → Option Replication.Bundle),
      raw pre.val = name target → result ≠ .Rejected →
      rows.length = (width five).val → inner (raw body.val) = some (summary crc s) →
      Emissions target.1 five crc 0 rs (entries s) →
      decode (raw s.current.val) = some (bundle w n attrs side) →
      ∃ a, replica.seal_trailer pairAdapter f pre body = ok a ∧
        let trailer := Array.to_slice a
        replica.publish (barriers other (fun i => completed (attempt i) pre body trailer))
          () five = ok (result,()) →
        2 * faults (fun i => output (attempt i) pre body trailer) 0 rows < rows.length →
        ∃ (g : Replication.Group Summary (summary crc s)) (m : Concrete g)
          (len : Word) (size : Size) (slots : Slots) (out : Option Data),
          g.envelope = wire f (name target) (raw body.val) ∧
          g.decode = dec f (name target) inner ∧ m.five = target.2.1 ∧
          len.val = size.val ∧ slots.val = rows.map (ReplicaSize.gated len) ∧
          m.slots = exactSlots size slots ∧
          readChain m target.1 five diff crc rs = ok out ∧ out = some (raw s.current.val) ∧
          decoded decode target.1.val v.number out = some (attrs side,v) ∧
          v.value.Valid ∧ Above v last ∧ AG engine (w,p,recovered side) (guarantee engine last) := by
  intro ys side v
  obtain ⟨scan,target,listed,newest,id,_⟩ := wholeRestart h prior x fresh kept removed items order five uniform attrs
  refine ⟨scan,target,listed,newest,id,?_⟩
  intro diff s _ hist f pre body attempt other result rows inner crc rs decode named nonrej configured headers parts codec
  obtain ⟨a,enc,derive⟩ := commitGroup f pre body five attempt other result rows configured nonrej inner headers
  refine ⟨a,enc,?_⟩
  intro trailer run budget
  obtain ⟨len,g,m,size,slots,env,decoder,wid,sz,io,actual,_⟩ := derive run budget
  rw [named] at env decoder
  have good := StrategyWrites.bridge engine (erase h) side (Replication.allowed p kept)
  have media : MigrationCTL.decode (bundle w n attrs side).media = some v.value := good.2.1.1
  have number : (bundle w n attrs side).generation = target.1.val := by
    rw [id]; unfold side chosen; split <;> simp [bundle]
  refine ⟨g,m,len,size,slots,_,env,decoder,wid.trans (uniform target listed).symm,sz,io,actual,
    readTimeline hist (emittedParts parts) m,rfl,?_,good.2.1.2.1,good.2.2.1,(restartSafety h kept).2⟩
  simp [decoded,codec,number,media]
  rfl

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
