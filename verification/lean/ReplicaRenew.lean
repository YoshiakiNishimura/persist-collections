import ReplicaManifestCTL
namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage
open Adaptive.TypedGraph
open ReplicationUnits (Edit Data literal header)
open Planner.Folding (source)
open scoped Classical
noncomputable section
open ReplicaAdapter ReplicaPipeline ReplicaName ReplicaNamespace

inductive StagedPlan (five : Bool) (m : Manifest) : Prop where
  | staged (f : PairDigest) (pre body : Buffer)
      (attempt : Nat → Attempt) (other : replica.Barrier → Bool)
      (result : replica.Outcome) (rows : List ReplicaSize.Row)
      (configured : rows.length = (width five).val)
      (accepted : result ≠ .Rejected)
      (inner : Payload → Option Manifest) (checked : inner (raw body.val) = some m)
      (writes : ∀ a, replica.seal_trailer pairAdapter f pre body = ok a →
        let trailer := Array.to_slice a
        replica.publish (barriers other (fun i => completed (attempt i) pre body trailer))
          () five = ok (result,()) ∧
        2 * faults (fun i => output (attempt i) pre body trailer) 0 rows < rows.length)

theorem renewVote {five m} (h : StagedPlan five m) :
    ∃ (g : Replication.Group Manifest m) (v : Concrete g), v.five = five := by
  cases h with
  | staged f pre body attempt other result rows configured accepted inner checked writes =>
    obtain ⟨a,enc,k⟩ := commitGroup f pre body _ attempt other result rows configured accepted inner checked
    obtain ⟨run,budget⟩ := writes a enc
    obtain ⟨_,g,v,_,_,_,_,eq,_⟩ := k run budget
    exact ⟨g,v,eq⟩

def reload (head : Word) (d : Storage) (rs : List Part) (hdr : Summary) :
    Result (Option PriorImage) := do
  let loaded ← readParts head d.five d.crc rs
  match loaded with
  | none => ok none
  | some blocks => do
    let image ← checkedFold d.crc hdr blocks
    ok (image.bind (convertImage hdr blocks))

inductive Renewals (diff : Bool) : Word → ChainImage → List Word → Storage → List Part → Prop where
  | start {head s os d rs} (w : Writer diff head s os)
      (out : writeEdits d 0 os (entries s) = some rs)
      (live : SurvivingEdits d 0 os (entries s))
      (pub : StagedPlan d.five (fullPlan d.crc s os)) : Renewals diff head s os d rs
  | step {head s os d rs t prior xs rows} (prev : Renewals diff head s os d rs)
      (fresh : Word) (inc : head.val < fresh.val) (next : Buffer)
      (limit : next.val.length ≤ vecLimit) (dest : Storage)
      (load : reload head d rs (summary d.crc s) = ok (some prior))
      (stage : typedStage diff prior.headers prior.blocks prior.current next = ok (some xs))
      (adv : advance diff s next = ok (some t))
      (emit : replica.emit_edits source (editSink (positional dest fresh (retained prior)
        ((fullPlan d.crc s os).parts.map Descriptor.origin))) xs [] = ok (.Ok (),rows))
      (live : SurvivingEdits dest 0 (origins fresh (entries s) os (entries t)) (entries t))
      (pub : StagedPlan dest.five (fullPlan dest.crc t (origins fresh (entries s) os (entries t)))) :
      Renewals diff fresh t (origins fresh (entries s) os (entries t)) dest rows

theorem repeatRead {diff head s os d rs} (trace : Renewals diff head s os d rs) :
    Writer diff head s os ∧ writeEdits d 0 os (entries s) = some rs ∧
    SurvivingEdits d 0 os (entries s) ∧
    ∃ (g : Replication.Group Manifest (fullPlan d.crc s os)) (v : Concrete g),
      v.five = d.five ∧ readFull v head diff d = ok (some (raw s.current.val)) := by
  induction trace with
  | start w out live pub =>
    obtain ⟨g,v,width⟩ := renewVote pub
    exact ⟨w,out,live,g,v,width,(fullRead w out live v).2⟩
  | step prev fresh inc next limit dest load stage adv emit live pub ih =>
    obtain ⟨w,out,alive,g,v,_,_⟩ := ih
    obtain ⟨plan,p,t,xs,vote,_,read,_,_,a,b,writer,_,iff⟩ :=
      votedEmission w out alive v fresh inc next limit dest
    rw [ReplicaVote.readSpec] at vote
    simp only [Result.ok.injEq,Option.some.injEq] at vote
    subst plan
    simp only [readPrior,ReplicaVote.readSpec,bind_ok] at read
    unfold reload at load
    have pe := read.symm.trans load
    have te := a.symm.trans adv
    simp only [Result.ok.injEq,Option.some.injEq] at pe te
    subst p t
    have xe := b.symm.trans stage
    simp only [Result.ok.injEq,Option.some.injEq] at xe
    subst xs
    have written := (iff _).mp emit
    obtain ⟨group,c,width⟩ := renewVote pub
    exact ⟨writer,written,live,group,c,width,(fullRead writer written live c).2⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
