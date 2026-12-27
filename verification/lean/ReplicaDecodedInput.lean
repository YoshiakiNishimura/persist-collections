import ReplicaEditInput
namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage
open Adaptive.TypedGraph
open ReplicationUnits (Edit Data literal header)
open Planner.Folding (source)
open scoped Classical
noncomputable section

def typedSize (n : Nat) : Option Size :=
  if h : n < 2^UScalarTy.Usize.numBits then some (UScalar.ofNatCore n h) else none

def typedHeader (p : Nat × Nat) : Option (Size × Size) := do
  return (← typedSize p.1, ← typedSize p.2)

def typedBlock (x : Data) : Option Buffer :=
  if h : (x.map unpack).length ≤ Usize.max then some (Slice.from (x.map unpack) h) else none

theorem sizeInverse (n : Size) : typedSize n.val = some n := by
  rw [typedSize,dite_eq_left n.hBounds]
  rfl

theorem blockInverse (b : Buffer) : typedBlock (raw b.val) = some b := by
  unfold typedBlock
  have ok : ((raw b.val).map unpack).length ≤ Usize.max := by rw [unpackRaw]; exact b.property
  rw [dite_eq_left ok,Option.some.injEq]
  ext
  simp [unpackRaw]

def inputHeaders (xs : List DiskEdit) := xs.map fun x => (x.1,x.2.1)
def inputBlocks (xs : List DiskEdit) := xs.map fun x => x.2.2

theorem decodeLists (xs : List DiskEdit) :
    ((xs.map toEdit).map header).mapM typedHeader = some (inputHeaders xs) ∧
    ((xs.map toEdit).map Edit.body).mapM typedBlock = some (inputBlocks xs) := by
  induction xs with
  | nil => simp [inputHeaders,inputBlocks]
  | cons x xs ih =>
    simp only [List.map_cons,List.mapM_cons,ih.1,ih.2]
    simp [typedHeader,header,toEdit,sizeInverse,blockInverse,inputHeaders,inputBlocks]

theorem projections (xs : List DiskEdit) :
    headerValues (inputHeaders xs) = (xs.map toEdit).map header ∧
    bodyValues (inputBlocks xs) = (xs.map toEdit).map Edit.body := by
  simp [headerValues,inputHeaders,bodyValues,inputBlocks,List.map_map,Function.comp_def,toEdit,header]

structure PriorImage where
  headers : List (Size × Size)
  blocks : List Buffer
  current : Buffer

def convertImage (m : Summary) (blocks : List Data) (bytes : Data) : Option PriorImage := do
  let hs ← m.headers.mapM typedHeader
  let bs ← blocks.mapM typedBlock
  if hs.length ≠ bs.length ∨ bs = [] then none
  else return ⟨hs,bs,← typedBlock bytes⟩

def readPrior {m : Summary} {g : Replication.Group Summary m} (manifest : Concrete g)
    (head : Word) (d : Storage) (rs : List Part) : Result (Option PriorImage) := do
  let metaData ← ReplicaVote.read manifest
  match metaData with
  | none => ok none
  | some hdr => do
    let loaded ← readParts head d.five d.crc rs
    match loaded with
    | none => ok none
    | some blocks => do
      let image ← checkedFold d.crc hdr blocks
      ok (image.bind (convertImage hdr blocks))

theorem readPriorSpec {diff head s os rs} {d : Storage} (writer : Writer diff head s os)
    (run : writeEdits d 0 os (entries s) = some rs)
    (live : SurvivingEdits d 0 os (entries s))
    {g : Replication.Group Summary (summary d.crc s)} (manifest : Concrete g) :
    ∃ prior, readPrior manifest head d rs = ok (some prior) ∧
      headerValues prior.headers = (entries s).map header ∧
      bodyValues prior.blocks = (entries s).map Edit.body ∧
      prior.current = s.current := by
  obtain ⟨hist,_,files⟩ := chainSlots writer run live
  obtain ⟨_,_,_,read,_⟩ := partGroups (emittedParts files)
  obtain ⟨xs,items,_⟩ := inputExists writer
  obtain ⟨hs,bs⟩ := decodeLists xs
  obtain ⟨headers,blocks⟩ := projections xs
  rw [items] at hs bs headers blocks
  have nonempty : inputBlocks xs ≠ [] := by
    intro empty
    simp [empty,bodyValues,entries] at blocks
  have size : (inputHeaders xs).length = (inputBlocks xs).length := by
    simp [inputHeaders,inputBlocks]
  refine ⟨⟨inputHeaders xs,inputBlocks xs,s.current⟩,?_,headers,blocks,rfl⟩
  simp only [readPrior,ReplicaVote.readSpec,bind_ok,read,foldTimeline hist,Option.bind_some]
  simp only [convertImage,summary,hs,bs,Option.bind_eq_bind,Option.bind_some,size,
    ne_eq,not_true_eq_false,nonempty,or_self,ite_false,blockInverse]
  rfl

theorem decodedEmission {diff head s os rs} {d : Storage} (writer : Writer diff head s os)
    (run : writeEdits d 0 os (entries s) = some rs)
    (live : SurvivingEdits d 0 os (entries s))
    {g : Replication.Group Summary (summary d.crc s)} (manifest : Concrete g)
    (fresh : Word) (inc : head.val < fresh.val) (next : Buffer)
    (limit : next.val.length ≤ vecLimit) (dest : Storage) :
    ∃ prior t xs, readPrior manifest head d rs = ok (some prior) ∧
      advance diff s next = ok (some t) ∧
      typedStage diff prior.headers prior.blocks prior.current next = ok (some xs) ∧
      let targets := origins fresh (entries s) os (entries t)
      Writer diff fresh t targets ∧
      (∀ rows, replica.emit_edits source (editSink (recordEdit dest targets)) xs [] = ok (.Ok (),rows) ↔
        writeEdits dest 0 targets (entries t) = some rows) ∧
      (writeEdits dest 0 targets (entries t) = none ↔
        ∃ pre x post seen, xs = pre ++ x::post ∧
          replica.emit_edits source (editSink (recordEdit dest targets)) pre [] = ok (.Ok (),seen) ∧
          recordEdit dest targets seen x = (.Err (),seen) ∧
          replica.emit_edits source (editSink (recordEdit dest targets)) xs [] = ok (.Err (),seen)) := by
  obtain ⟨prior,read,headers,blocks,current⟩ := readPriorSpec writer run live manifest
  obtain ⟨t,xs,adv,stage,post⟩ :=
    nextEmission writer prior.headers prior.blocks next headers blocks fresh inc limit dest
  exact ⟨prior,t,xs,read,adv,by rw [current,stage],post⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
