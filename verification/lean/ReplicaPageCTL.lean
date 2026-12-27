import ReplicaSlotContract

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

theorem pageRestart {c q w p last} (h : History c q (w,p,running) last)
    {n} {xs : List Gen} (prior : Live n xs) (x : Gen) (fresh : x.1.val = n+1)
    (kept removed : Bool) (items : List (Name (Bool × UnitKind)))
    (order : (cut xs x n p kept removed).Perm (publicEntries items))
    (five : Bool) (uniform : ∀ y ∈ publicEntries items, y.2.1 = five)
    (attrs : Side → Payload) (ctx : Side → AdaptiveReplication.Context) :
    let ys := publicEntries items
    let side := chosen p kept
    let v := MigrationCTL.version w side
    let strategy := layout (ctx side) (survivor c q side)
    inspect Prod.fst none [] items = ok (some ys) ∧
    ∃ target ∈ ys, replica.newest source ys = ok (some target) ∧
      target.1.val = (if Replication.visible p kept then n+1 else n) ∧
      (target.2.2 = .page → strategy = .page →
      ∀ (f : PairDigest) (pre body : Buffer) (attempt : Nat → Attempt)
        (other : replica.Barrier → Bool) (result : replica.Outcome)
        (rows : List ReplicaSize.Row) (inner : Payload → Option (List (Nat × Nat)))
        (d : Storage) (old : List ReplicationUnits.Edit) (os : List Word)
        (rs : List Part) (b : Buffer) (decode : Data → Option Replication.Bundle),
      let bytes := raw b.val
      raw pre.val = name target → result ≠ .Rejected →
      rows.length = (width five).val →
      inner (raw body.val) = some ((plan strategy bytes).map header) →
      d.five = five → Previous target.1 old os →
      replica.emit_pages (pageSink (staging target.1 old os (writeRecord d))) [] b =
        ok (.Ok (),rs) →
      SurvivingPages d target.1 old os 0 (ReplicationUnits.pages bytes) →
      decode bytes = some (bundle w n attrs side) →
      ∃ a, replica.seal_trailer pairAdapter f pre body = ok a ∧
        let trailer := Array.to_slice a
        replica.publish (barriers other (fun i => completed (attempt i) pre body trailer))
          () five = ok (result,()) →
        2 * faults (fun i => output (attempt i) pre body trailer) 0 rows < rows.length →
        let debris := (ys.filter fun y => decide (y ≠ target)).map fun y => y.1.val
        ∃ (g : Packed strategy (bundle w n attrs side)) (m : Concrete g.image.manifest)
          (bs : Bodies g.image.bodies) (len : Word) (size : Size) (slots : Slots),
          g.bytes = bytes ∧ g.decode = decode ∧
          g.image.manifest.envelope = wire f (name target) (raw body.val) ∧
          g.image.manifest.decode = dec f (name target) inner ∧ m.five = target.2.1 ∧
          len.val = size.val ∧ slots.val = rows.map (ReplicaSize.gated len) ∧
          m.slots = exactSlots size slots ∧ aligned five rs (observed bs) ∧
          readParts target.1 five d.crc rs = ReplicaVote.collect bs ∧
          ReplicaVote.load (img := g.image) m bs = ok (some bytes) ∧
          ReplicaVote.readHead target.1.val debris g m bs v.number = ok (some (attrs side,v)) ∧
          v.value.Valid ∧ Above v last ∧ AG engine (w,p,recovered side) (guarantee engine last)) := by
  intro ys side v strategy
  obtain ⟨scan,target,listed,newest,id,proof⟩ :=
    unitRestart h prior x fresh kept removed items order five uniform attrs ctx
  refine ⟨scan,target,listed,newest,id,?_⟩
  intro tag page f pre body attempt other result rows inner d old os rs b decode bytes
    named nonrej configured headers policy previous emitted survive codec
  obtain ⟨written,files,_,_⟩ := recoveredPages previous d b rs emitted survive
  have parts : Parts target.1 five d.crc 0 rs (plan strategy bytes) := by
    rw [page,← policy]
    exact emittedParts (pageEmissions written files)
  have matchesKind : target.2.2 = kind strategy := by rw [tag,page]; rfl
  exact proof matchesKind (by simp [tag]) f pre body attempt other result rows inner d.crc
    rs bytes decode named nonrej configured headers parts codec

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
