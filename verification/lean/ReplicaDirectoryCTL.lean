import ReplicaDirectory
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

inductive DirectoryEvidence (tree : PublicTree) (target : Gen) (children : Children)
    (decode : Data → Option Replication.Bundle) (expected : Replication.Bundle) : Prop where
  | recorded (diff : Bool) (s : ChainImage) (os : List Word) (d : Storage)
      (kind : target.2.2 = if diff then .diff else .log)
      (writer : Writer diff target.1 s os)
      (trace : DirectoryTrace d target tree children s os) (policy : d.five = target.2.1)
      (codec : decode (raw s.current.val) = some expected)
      (f : PairDigest) (pre body : Buffer) (attempt : Nat → Attempt)
      (other : replica.Barrier → Bool) (result : replica.Outcome) (rows : List ReplicaSize.Row)
      (named : raw pre.val = name target)
      (configured : rows.length = (width d.five).val)
      (accepted : result ≠ .Rejected)
      (inner : Payload → Option Manifest) (checked : inner (raw body.val) = some (fullPlan d.crc s os))
      (writes : ∀ a, replica.seal_trailer pairAdapter f pre body = ok a →
        let trailer := Array.to_slice a
        replica.publish (barriers other (fun i => completed (attempt i) pre body trailer))
          () d.five = ok (result,()) ∧
        2 * faults (fun i => output (attempt i) pre body trailer) 0 rows < rows.length)

theorem directoryCTL {c q w p last} (h : History c q (w,p,running) last)
    {n} {xs : List Gen} (prior : Live n xs) (x : Gen) (fresh : x.1.val = n+1)
    (kept removed : Bool) (items : List (Name (Bool × UnitKind)))
    (order : (cut xs x n p kept removed).Perm (publicEntries items))
    (five : Bool) (uniform : ∀ y ∈ publicEntries items, y.2.1 = five)
    (attrs : Side → Payload) (decode : Data → Option Replication.Bundle)
    {before : PublicTree} (listed : ListsTree before xs) (staged : Children)
    (evidence :
      let tree := directoryCut before x n staged p kept removed
      let expected := bundle w n attrs (chosen p kept)
      if Replication.visible p kept then DirectoryEvidence tree x staged decode expected
      else ∀ old ∈ xs, old.1.val = n → ∀ children, before old = some children →
        DirectoryEvidence tree old children decode expected) :
    let ys := publicEntries items
    let side := chosen p kept
    let v := MigrationCTL.version w side
    inspect Prod.fst none [] items = ok (some ys) ∧
    ∃ target ∈ ys, replica.newest source ys = ok (some target) ∧
      ∃ children, directoryCut before x n staged p kept removed target = some children ∧
      (if Replication.visible p kept then target = x ∧ children = staged
        else target ∈ xs ∧ before target = some children) ∧
      ∃ (diff : Bool) (d : Storage) (s : ChainImage) (os : List Word)
        (g : Replication.Group Manifest (fullPlan d.crc s os)) (m : Concrete g),
        target.2.2 = (if diff then .diff else .log) ∧ m.five = target.2.1 ∧
        ReplicaVote.read m = ok (some (fullPlan d.crc s os)) ∧
        readFull m target.1 diff d = ok (some (raw s.current.val)) ∧
        decoded decode target.1.val v.number (some (raw s.current.val)) = some (attrs side,v) ∧
        v.value.Valid ∧ Above v last ∧ AG engine (w,p,recovered side) (guarantee engine last) := by
  intro ys side v
  obtain ⟨scan,target,mem,newest,id,applyVote⟩ :=
    manifestRestart h prior x fresh kept removed items order five uniform attrs
  have member := order.mem_iff.mpr mem
  obtain ⟨which,lookup,present⟩ := selectedChildren prior listed x fresh staged p kept removed member id
  obtain ⟨children,found⟩ := Option.ne_none_iff_exists'.mp present
  have origin := lookup.symm.trans found
  refine ⟨scan,target,mem,newest,children,found,?_,?_⟩
  · split
    next visible =>
      rw [ite_eq_left visible] at which origin
      exact ⟨which,(Option.some.inj origin).symm⟩
    next hidden =>
      rw [ite_eq_right hidden] at which origin
      exact ⟨which,origin⟩
  have proved : DirectoryEvidence (directoryCut before x n staged p kept removed)
      target children decode (bundle w n attrs side) := by
    dsimp only at evidence
    split at evidence
    next visible =>
      rw [ite_eq_left visible] at which origin
      rw [which,← Option.some.inj origin]
      exact evidence
    next hidden =>
      rw [ite_eq_right hidden] at which origin id
      exact evidence target which id children origin
  cases proved with
  | recorded diff s os d kind writer trace policy codec f pre body attempt other result rows named configured accepted inner checked writes =>
    obtain ⟨rs,run,survive⟩ := traceFacts (directoryTraceFacts prior listed x fresh staged p kept removed member id origin trace)
    have eq := policy.trans (uniform target mem)
    subst five
    obtain ⟨a,enc,finish⟩ := applyVote diff s kind os writer f pre body attempt other result rows
      inner d rs decode named accepted configured checked rfl run survive codec
    obtain ⟨pub,budget⟩ := writes a enc
    obtain ⟨g,m,_,_,_,out,_,_,wid,_,_,_,vote,_,read,eqOut,_,decodedOut,safe⟩ := finish pub budget
    subst out
    exact ⟨diff,d,s,os,g,m,kind,wid,vote,read,decodedOut,safe⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
