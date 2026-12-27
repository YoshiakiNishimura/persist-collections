import ReplicaTimeline

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage ReplicaName ReplicaNamespace
open scoped Classical
noncomputable section
open ByteWrite (Events)
open ReplicaAdapter ReplicaPipeline
open Adaptive.TypedGraph
open ReplicationUnits (Data Edit Votes)
open Planner.Folding (source)

def projected (p : Patch) : Edit := ⟨p.left.val,p.right.val,raw p.body.val⟩

theorem rawFold (ps : List Patch) (a : List Std.U8) :
    raw (ps.foldl ReplicaStorage.splice a) =
    (ps.map projected).foldl ReplicationUnits.splice (raw a) := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons,List.map_cons,ih]
    simp [ReplicaStorage.splice,ReplicationUnits.splice,projected,raw]

def Fits : Data → List Edit → Prop
  | _, [] => True
  | a, e::es => (ReplicationUnits.splice a e).length ≤ vecLimit ∧
    Fits (ReplicationUnits.splice a e) es

def Ordered (head : Word) : Word → List Word → Prop
  | _, [] => True
  | prior, o::os => prior.val < o.val ∧ o.val ≤ head.val ∧ Ordered head o os

theorem acceptPatches (head prior : Word) (ps : List Patch) (a : Data)
    (legal : Legal a (ps.map projected)) (fits : Fits a (ps.map projected))
    (ordered : Ordered head prior (ps.map Patch.origin)) :
    accepts head a.length prior ps := by
  induction ps generalizing prior a with
  | nil => trivial
  | cons p ps ih =>
    have within : p.left.val + p.right.val ≤ a.length := legal.1
    have size : (ReplicationUnits.splice a (projected p)).length =
        p.left.val + p.body.val.length + p.right.val := by
      simp [ReplicationUnits.splice,projected,raw]; omega
    refine ⟨ordered.1,ordered.2.1,within,?_,?_⟩
    · rw [← size]; exact fits.1
    · rw [← size]; exact ih p.origin _ legal.2 fits.2 ordered.2.2

theorem replayTimeline {diff s} (hist : Timeline diff s) (head prior : Word) (ps : List Patch)
    (same : ps.map projected = s.edits)
    (fits : Fits (raw s.base.val) s.edits)
    (ordered : Ordered head prior (ps.map Patch.origin)) :
    (∃ b, replica.replay_edits source (ReplicaStorage.adapter (fun _ _ _ _ => true))
      (ps.map ReplicaStorage.encode) s.base prior head = ok (true,b)) ∧
    ∀ allow b, replica.replay_edits source (ReplicaStorage.adapter allow)
      (ps.map ReplicaStorage.encode) s.base prior head = ok (true,b) → b = s.current := by
  obtain ⟨correct,legal⟩ := timelineOk hist
  have lit : ReplicationUnits.splice [] (ReplicationUnits.literal (raw s.base.val)) =
      raw s.base.val := by simp [ReplicationUnits.splice,ReplicationUnits.literal]
  have tail := legal.2
  rw [lit] at tail
  constructor
  · apply (exactAcceptance _ _ _ _).mp
    have proof := acceptPatches head prior ps (raw s.base.val) (by rw [same]; exact tail)
      (by rw [same]; exact fits) ordered
    simpa [raw] using proof
  intro allow b run
  rw [loopSpec] at run
  obtain ⟨flag,out,eq,chain⟩ := ReplicaStorage.sound allow head ps s.base prior
  rw [run,Result.ok.injEq,Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl⟩ := eq
  have sameBytes : raw b.val = raw s.current.val := by
    rw [replayExact (chain rfl),rawFold,same]
    simpa only [entries,List.foldl_cons,lit] using correct.2
  have bytes := congrArg (List.map unpack) sameBytes
  rw [unpackRaw,unpackRaw] at bytes
  ext
  rw [bytes]

theorem patches {head five crc i rs es} (parts : Parts head five crc i rs es)
    (old : Data) (bound : old.length ≤ Usize.max)
    (legal : Legal old es) (fits : Fits old es) :
    ∃ ps : List Patch, ps.map projected = es ∧ ps.map Patch.origin = rs.map Part.origin := by
  induction parts generalizing old with
  | nil => exact ⟨[],rfl,rfl⟩
  | @cons i r e b size rs es one rest ih =>
    have le : e.left + e.right ≤ old.length := legal.1
    let l : Size := UScalar.ofNatCore e.left (by scalar_tac)
    let z : Size := UScalar.ofNatCore e.right (by scalar_tac)
    obtain ⟨ps,eq,origins⟩ := ih (ReplicationUnits.splice old e)
      (fits.1.trans (Nat.div_le_self _ _)) legal.2 fits.2
    refine ⟨⟨l,z,r.origin,b⟩::ps,?_,by simp [origins]⟩
    simp [projected,l,z,UScalar.ofNatCore_val_eq,one.body,eq]

def originChain (head : Word) : List Part → Prop
  | [] => False
  | r::rs => Ordered head r.origin (rs.map Part.origin)

theorem extractedHistory {diff s head five crc rs} (hist : Timeline diff s)
    (parts : Parts head five crc 0 rs (entries s))
    (fits : Fits (raw s.base.val) s.edits) (ordered : originChain head rs) :
    ∃ (prior : Word) (ps : List Patch),
      prior :: ps.map Patch.origin = rs.map Part.origin ∧ ps.map projected = s.edits ∧
      replica.replay_edits source (ReplicaStorage.adapter (fun _ _ _ _ => true))
        (ps.map ReplicaStorage.encode) s.base prior head = ok (true,s.current) ∧
      ∀ allow b, replica.replay_edits source (ReplicaStorage.adapter allow)
        (ps.map ReplicaStorage.encode) s.base prior head = ok (true,b) → b = s.current := by
  unfold entries at parts
  cases parts with
  | @cons _ r _ _ _ rest _ first tail =>
    have legal := (timelineOk hist).2.2
    simp only [ReplicationUnits.literal,ReplicationUnits.splice,List.take_zero,List.length_nil,
      Nat.sub_zero,List.drop_zero,List.append_nil,List.nil_append] at legal
    obtain ⟨ps,same,origins⟩ := patches tail (raw s.base.val)
      (by simp [raw]) legal fits
    obtain ⟨⟨b,exec⟩,safe⟩ := replayTimeline hist head r.origin ps same fits (by rw [origins]; exact ordered)
    rw [safe _ _ exec] at exec
    exact ⟨r.origin,ps,by simp [origins],same,exec,safe⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
