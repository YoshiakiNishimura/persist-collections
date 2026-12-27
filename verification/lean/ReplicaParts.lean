import ReplicaWhole

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage ReplicaName ReplicaNamespace
open scoped Classical
noncomputable section
open ByteWrite (Events)
open ReplicaAdapter ReplicaPipeline
open Adaptive.TypedGraph
open ReplicationUnits (Data Edit Votes)

structure Part where
  origin : Word
  index : Size
  len : Size
  sum : UInt32
  slots : Slots

def partRead (head : Word) (five : Bool) (crc : Checksum) (r : Part) :
    Result (Option Data) := do
  let valid ← replica.valid_origin r.origin head
  if valid then
    let length ← replica.frame_len r.len
    match length with
    | none => ok none
    | some size => do
      let b ← taggedRead (exactSlots size r.slots) five r.origin r.index r.len crc r.sum
      ok (b.map fun x => raw x.val)
  else ok none

def readParts (head : Word) (five : Bool) (crc : Checksum) :
    List Part → Result (Option (List Data))
  | [] => ok (some [])
  | r::rs => do
    let first ← partRead head five crc r
    match first with
    | none => ok none
    | some x => do
      let xs ← readParts head five crc rs
      ok (xs.map (x :: ·))

structure SoundPart (head : Word) (five : Bool) (crc : Checksum) (i : Nat)
    (r : Part) (e : Edit) (b : Buffer) (size : Size) : Prop where
  pos : r.index.val = i
  origin : replica.valid_origin r.origin head = ok true
  frame : replica.frame_len r.len = ok (some size)
  len : r.len.val = b.val.length
  sum : r.sum = crc (raw b.val)
  body : raw b.val = e.body
  configured : r.slots.val.length = (width five).val
  damage : 2 * (r.slots.val.length - (r.slots.val.map value).count
    (some (tag r.origin i ++ e.body))) < r.slots.val.length

theorem partGroup {head five crc i r e b size} (h : SoundPart head five crc i r e b size) :
    ∃ (g : Replication.Group Data e.body) (c : Concrete g),
      c.slots = exactSlots size r.slots ∧ c.five = five ∧
      g.envelope = tag r.origin i ++ e.body ∧
      partRead head five crc r = ok (some e.body) ∧ partRead head five crc r = ReplicaVote.read c := by
  have copies := h.damage
  rw [h.configured,← h.pos,← h.body] at copies
  have maj : (width five).val / 2 < (r.slots.val.map value).count
      (some (tag r.origin r.index.val ++ raw b.val)) := by omega
  have run := (filteredFrame size r.slots five r.origin r.index r.len crc r.sum b h.frame).mpr
    ((taggedReadIff _ _ _ _ _ _ _ _).mpr ⟨h.configured,maj,h.len,h.sum⟩)
  have read : partRead head five crc r = ok (some e.body) := by
    simp [partRead,h.origin,h.frame,run,h.body]
  obtain ⟨sz,cnt,_,_⟩ := (taggedReadIff _ _ _ _ _ _ _ _).mp run
  have odd : (width five).val = 2*((width five).val/2)+1 := by cases five <;> decide
  let g : Replication.Group Data e.body := {
    k := (width five).val / 2
    slots := (exactSlots size r.slots).val.map value
    envelope := tag r.origin r.index.val ++ raw b.val
    decode := fun p => (decodeFrame crc r.origin r.index.val r.len.val r.sum p).map fun x => raw x.val
    width := by rw [List.length_map,sz]; exact odd
    budget := by rw [List.length_map,sz]; omega
    checked := by rw [h.len,h.sum,roundFrame,Option.map_some,h.body]
  }
  let c : Concrete g := ⟨exactSlots size r.slots,five,rfl,odd⟩
  exact ⟨g,c,rfl,rfl,by simp [g,h.pos,h.body],read,read.trans (ReplicaVote.readSpec c).symm⟩

inductive Parts (head : Word) (five : Bool) (crc : Checksum) :
    Nat → List Part → List Edit → Prop where
  | nil {i} : Parts head five crc i [] []
  | cons {i r e b size rs es} (one : SoundPart head five crc i r e b size)
      (tail : Parts head five crc (i+1) rs es) : Parts head five crc i (r::rs) (e::es)

def observed {es} {v : Votes es} : Bodies v → List (Slots × Bool)
  | .nil => []
  | .cons c rest => (c.slots,c.five)::observed rest

def filtered (five : Bool) (r : Part) (size : Size) :=
  (exactSlots size r.slots,five)

def aligned (five : Bool) (rs : List Part) (obs : List (Slots × Bool)) : Prop :=
  List.Forall₂ (fun r x => ∃ size, replica.frame_len r.len = ok (some size) ∧
    x = filtered five r size) rs obs

theorem partGroups {head five crc i rs es} (h : Parts head five crc i rs es) :
    ∃ (v : Votes es) (bs : Bodies v), aligned five rs (observed bs) ∧
      readParts head five crc rs = ok (some (es.map Edit.body)) ∧
      readParts head five crc rs = ReplicaVote.collect bs := by
  induction h with
  | nil => exact ⟨.nil,.nil,.nil,rfl,rfl⟩
  | @cons i r e b size rs es one tail ih =>
    obtain ⟨g,c,s,w,_,read,_⟩ := partGroup one
    obtain ⟨v,bs,alignedTail,done,_⟩ := ih
    have run : readParts head five crc (r::rs) = ok (some ((e::es).map Edit.body)) := by
      simp [readParts,read,done]
    refine ⟨.cons g v,.cons c bs,?_,run,run.trans (bodiesSpec _).symm⟩
    exact List.Forall₂.cons ⟨size,one.frame,by simp [filtered,s,w]⟩ alignedTail

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
