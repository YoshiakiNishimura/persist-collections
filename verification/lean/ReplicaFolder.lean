import ReplicaDirectoryCTL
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

structure Folder where
  parts : Children
  manifest : Nat → ReplicaSize.Row

abbrev Folders := Gen → Option Folder

def folderParts (dirs : Folders) : PublicTree := fun y => (dirs y).map Folder.parts

def folderCut (before : Folders) (x : Gen) (n : Nat) (staged : Folder)
    (phase : MigrationCTL.Phase) (kept removed : Bool) : Folders :=
  if Replication.visible phase kept then
    let renamed := Function.update before x (some staged)
    if phase = .cleanup ∧ removed then
      fun y => if y.1.val = n then none else renamed y
    else renamed
  else before

theorem projectCut (before : Folders) (x : Gen) (n : Nat) (staged : Folder)
    (phase : MigrationCTL.Phase) (kept removed : Bool) :
    folderParts (folderCut before x n staged phase kept removed) =
      directoryCut (folderParts before) x n staged.parts phase kept removed := by
  funext y
  unfold folderParts folderCut directoryCut
  by_cases eq : y = x <;> split_ifs <;> simp_all <;> split <;> rfl

def Folder.rows (folder : Folder) (five : Bool) :=
  (List.range (width five).val).map folder.manifest

inductive FolderEvidence (tree : Folders) (target : Gen) (folder : Folder)
    (inner : Payload → Option Manifest)
    (decode : Data → Option Replication.Bundle) (expected : Replication.Bundle) : Prop where
  | recorded (diff : Bool) (s : ChainImage) (os : List Word) (d : Storage)
      (kind : target.2.2 = if diff then .diff else .log)
      (writer : Writer diff target.1 s os)
      (trace : DirectoryTrace d target (folderParts tree) folder.parts s os) (policy : d.five = target.2.1)
      (codec : decode (raw s.current.val) = some expected)
      (f : PairDigest) (pre body : Buffer) (attempt : Nat → Attempt)
      (other : replica.Barrier → Bool) (result : replica.Outcome)
      (named : raw pre.val = name target)
      (accepted : result ≠ .Rejected)
      (checked : inner (raw body.val) = some (fullPlan d.crc s os))
      (writes : ∀ a, replica.seal_trailer pairAdapter f pre body = ok a →
        let trailer := Array.to_slice a
        replica.publish (barriers other (fun i => completed (attempt i) pre body trailer))
          () d.five = ok (result,()) ∧
        2 * faults (fun i => output (attempt i) pre body trailer) 0 (folder.rows d.five) < (width d.five).val)

theorem folderCTL {c q w p last} (h : History c q (w,p,running) last)
    {n} {xs : List Gen} (prior : Live n xs) (x : Gen) (fresh : x.1.val = n+1)
    (kept removed : Bool) (items : List (Name (Bool × UnitKind)))
    (order : (cut xs x n p kept removed).Perm (publicEntries items))
    (five : Bool) (uniform : ∀ y ∈ publicEntries items, y.2.1 = five)
    (attrs : Side → Payload) (decode : Data → Option Replication.Bundle)
    (inner : Payload → Option Manifest)
    {before : Folders} (listed : ListsTree (folderParts before) xs) (staged : Folder)
    (evidence :
      let tree := folderCut before x n staged p kept removed
      let expected := bundle w n attrs (chosen p kept)
      if Replication.visible p kept then FolderEvidence tree x staged inner decode expected
      else ∀ old ∈ xs, old.1.val = n → ∀ dir, before old = some dir →
        FolderEvidence tree old dir inner decode expected) :
    let ys := publicEntries items
    let side := chosen p kept
    let v := MigrationCTL.version w side
    inspect Prod.fst none [] items = ok (some ys) ∧
    ∃ target ∈ ys, replica.newest source ys = ok (some target) ∧
      ∃ dir, folderCut before x n staged p kept removed target = some dir ∧
      (if Replication.visible p kept then target = x ∧ dir = staged
        else target ∈ xs ∧ before target = some dir) ∧
      ∃ (diff : Bool) (d : Storage) (s : ChainImage) (os : List Word)
        (g : Replication.Group Manifest (fullPlan d.crc s os)) (m : Concrete g)
        (len : Word) (size : Size) (slots : Slots) (f : PairDigest),
        target.2.2 = (if diff then .diff else .log) ∧ m.five = target.2.1 ∧
        g.decode = dec f (name target) inner ∧ len.val = size.val ∧
        slots.val = (dir.rows five).map (ReplicaSize.gated len) ∧
        m.slots = exactSlots size slots ∧
        ReplicaVote.read m = ok (some (fullPlan d.crc s os)) ∧
        readFull m target.1 diff d = ok (some (raw s.current.val)) ∧
        decoded decode target.1.val v.number (some (raw s.current.val)) = some (attrs side,v) ∧
        v.value.Valid ∧ Above v last ∧ AG engine (w,p,recovered side) (guarantee engine last) := by
  intro ys side v
  obtain ⟨scan,target,mem,newest,id,applyVote⟩ :=
    manifestRestart h prior x fresh kept removed items order five uniform attrs
  have member := order.mem_iff.mpr mem
  obtain ⟨which,lookup,present⟩ :=
    selectedChildren prior listed x fresh staged.parts p kept removed member id
  rw [← projectCut] at present
  unfold folderParts at present
  obtain ⟨dir,found⟩ := Option.ne_none_iff_exists'.mp
    (show folderCut before x n staged p kept removed target ≠ none from
      fun eq => present (by rw [eq]; rfl))
  have branch : (if Replication.visible p kept then target = x ∧ dir = staged
        else target ∈ xs ∧ before target = some dir) := by
    unfold folderCut at found
    split at found
    next yes =>
      rw [ite_eq_left yes] at which ⊢
      refine ⟨which,?_⟩
      rw [which] at found
      split at found <;> simp [fresh] at found <;> exact found.symm
    next no =>
      rw [ite_eq_right no] at which ⊢
      exact ⟨which,found⟩
  refine ⟨scan,target,mem,newest,dir,found,branch,?_⟩
  have proved : FolderEvidence (folderCut before x n staged p kept removed)
      target dir inner decode (bundle w n attrs side) := by
    dsimp only at evidence
    split at evidence
    next yes =>
      rw [ite_eq_left yes] at branch
      rw [branch.1,branch.2]
      exact evidence
    next no =>
      rw [ite_eq_right no] at branch id
      exact evidence target branch.1 id dir branch.2
  cases proved with
  | recorded diff s os d kind writer trace policy codec f pre body attempt other result named accepted checked writes =>
    rw [projectCut] at trace
    have origin := lookup.symm
    rw [← projectCut] at origin
    simp only [folderParts,found,Option.map_some] at origin
    obtain ⟨rs,run,survive⟩ := traceFacts
      (directoryTraceFacts prior listed x fresh staged.parts p kept removed member id origin trace)
    have eq := policy.trans (uniform target mem)
    subst five
    obtain ⟨a,enc,finish⟩ := applyVote diff s kind os writer f pre body attempt other result
      (dir.rows d.five) inner d rs decode named accepted (by simp [Folder.rows]) checked rfl run survive codec
    obtain ⟨pub,budget⟩ := writes a enc
    obtain ⟨g,m,len,size,slots,out,_,decoder,wid,sz,io,actual,vote,_,read,eqOut,_,decodedOut,safe⟩ :=
      finish pub (by simpa [Folder.rows] using budget)
    subst out
    exact ⟨diff,d,s,os,g,m,len,size,slots,f,kind,wid,decoder,sz,io,actual,vote,read,decodedOut,safe⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
