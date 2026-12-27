import ReplicaSharedMedia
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

def byteItem (bytes : ByteWrite.Bytes) : Item :=
  if h : bytes.length ≤ Usize.max then some (alloc.vec.Vec.from bytes h) else none

def putSlots (start : Nat → Item) (base : Nat) (out : Nat → ByteWrite.Bytes) :
    Nat → Nat → Item
  | 0 => start
  | n+1 => Function.update (putSlots start base out n) (base+n) (byteItem (out n))

def manifestIds (base n : Nat) := (List.range n).map (fun i => base+i)

theorem confined (start : Nat → Item) (base : Nat) (out : Nat → ByteWrite.Bytes)
    (n w : Nat) (le : n ≤ w) :
    ManifestWrites (manifestIds base w) start (putSlots start base out n) := by
  induction n with
  | zero => exact .initial
  | succ n ih =>
    exact .write (ih (by omega)) (List.mem_map.mpr ⟨n,List.mem_range.mpr (by omega),rfl⟩) _

theorem putLookup (start : Nat → Item) (base : Nat) (out : Nat → ByteWrite.Bytes)
    {i n : Nat} (lt : i < n) :
    putSlots start base out n (base+i) = byteItem (out i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [putSlots]
    by_cases eq : i = n
    · simp [eq]
    · rw [Function.update_of_ne (by omega)]
      exact ih (by omega)

theorem separateRange {children : Children} {base : Nat}
    (below : ∀ path target, children path = some target → target.id < base) (n : Nat) :
    Separate children (manifestIds base n) := by
  intro path target eq mem
  obtain ⟨j,_,id⟩ := List.mem_map.mp mem
  have := below path target eq
  omega

theorem acceptedStore {five f pre body a other result} {attempt : Nat → Attempt}
    (encoded : replica.seal_trailer pairAdapter f pre body = ok a)
    (run : replica.publish (barriers other (fun i => completed (attempt i) pre body
      (Array.to_slice a))) () five = ok (result,()))
    (accepted : result ≠ .Rejected)
    (fits : (wire f (raw pre.val) (raw body.val)).length ≤ Usize.max)
    (start : Nat → Item) (base : Nat) :
    let out := fun i => output (attempt i) pre body (Array.to_slice a)
    let w := (width five).val
    let disk := putSlots start base out w
    ManifestWrites (manifestIds base w) start disk ∧
    ∀ i, i < w → (disk (base+i)).map (fun v => v.val) = some (out i) ∧
      raw (out i) = wire f (raw pre.val) (raw body.val) := by
  intro out w disk
  refine ⟨confined start base out w w le_rfl,?_⟩
  intro i hi
  have success := allSlots five other _ result run accepted i hi
  obtain ⟨rest,exec,flags⟩ := completedSpec (attempt i) pre body (Array.to_slice a)
  obtain ⟨create,sync⟩ := flags success
  rw [create,sync,success] at exec
  have staged : Staged f pre body (out i) := ⟨a,(attempt i).events,rest,encoded,exec⟩
  have eq := stagedWire staged
  rw [← eq,raw,List.length_map] at fits
  refine ⟨?_,eq⟩
  unfold disk
  rw [putLookup _ _ _ hi,byteItem,dite_eq_left fits,Option.map_some,alloc.vec.Vec.from_val]

theorem storedMedia {five f pre body a other result} {attempt : Nat → Attempt}
    (encoded : replica.seal_trailer pairAdapter f pre body = ok a)
    (run : replica.publish (barriers other (fun i => completed (attempt i) pre body
      (Array.to_slice a))) () five = ok (result,()))
    (accepted : result ≠ .Rejected)
    (fits : (wire f (raw pre.val) (raw body.val)).length ≤ Usize.max)
    (start : Nat → Item) (base : Nat) (folder : Folder) (fs : Inodes)
    (below : ∀ path target, folder.parts path = some target → target.id < base)
    (disk : fs.stored = putSlots start base
      (fun i => output (attempt i) pre body (Array.to_slice a)) (width five).val)
    (budget : 2 * fs.bad.length < (width five).val)
    (reads : ∀ i, i < (width five).val → base+i ∉ fs.bad →
      ∃ (n : Word) (file bytes : alloc.vec.Vec Std.U8),
        fs.observed (base+i) = some file ∧ (folder.manifest i).1 = some n ∧
        n.val = file.val.length ∧ ReadChunks (n.val+1) file.val bytes.val ∧
        (folder.manifest i).2 = some bytes) :
    ∃ m : ManifestMedia folder five (fun i => output (attempt i) pre body (Array.to_slice a)),
      m.fs = fs ∧ m.inode = (fun i => base+i) ∧
      Separate folder.parts (manifestIds base (width five).val) ∧
      ManifestWrites (manifestIds base (width five).val) start fs.stored := by
  obtain ⟨writes,complete⟩ := acceptedStore encoded run accepted fits start base
  refine ⟨⟨fs,fun i => base+i,fun _ _ _ _ => Nat.add_left_cancel,budget,?_,reads⟩,
    rfl,rfl,separateRange below _,by rw [disk]; exact writes⟩
  intro i hi
  rw [disk]
  exact (complete i hi).1

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
