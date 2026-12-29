import HistoryAdaptiveConflicts
import HistoryTable

namespace PersistCollectionsProofKernel.HistoryPublishedSweep
open Aeneas Aeneas.Std Result HistorySweep HistorySweepLoop HistoryPlannedSweep
open Maintenance.Allocator.Mutation.Recursive.HistoryGc
open HistoryRetention HistoryBarrierFeedback HistoryFeedback
open PersistCollections.BPlusTree.Cow.Sessions (Values run)
open PersistCollections.BPlusTree.Cow.Sessions.MVCC
open PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection
open HistoryBuckets (Batch build)
open HistoryChain (Published bases exact_walk)

theorem covers {pin : HistoryLinks.Node} {bs : List Batch} {log}
    (path : HistoryRounds.Timeline pin.generation log (HistoryBlocks.journal (bs.map build)))
    {g : Nat} (le : pin.generation.val ≤ g) :
    ∀ z ∈ log, g ≤ z.base → z.base ∈ (bases bs pin).reverse := by
  intro z hz h
  obtain ⟨v,hv,inside⟩ := List.mem_flatMap.mp (HistoryBlocks.retained_rows path z hz)
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
  have eq : z.base = b.base :=
    ((HistoryBlocks.layout (build b).base (build b).keys (build b).asc).2.1 z inside).1
  exact List.mem_reverse.mpr (List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨b,hb,eq.symm⟩,decide_eq_true (le.trans h)⟩)

open HistoryLinks (Node)
open HistoryFooter (Bytes)

def SweepSpec (old : Runtime) (o : Observation) (get : Node → Option Node)
    (pin root : Node) (bs : List Batch) (log : List Segment)
    (probes : List HistoryPins.Probe) (ps : List Nat) : Prop :=
    ∃ chain i, ∃ s : HistoryDecision.Settings,
      HistoryLinks.walk get pin.generation root = some (pin,chain) ∧
      model (planned old o) old.control.1 old.control.2.1 =
        some (i,code (selected (planned old o))) ∧
      configuredPlan (planned old o) root.generation = ok (s,ordered (selected (planned old o))) ∧
      ∀ (xs : List (Directory.Entry Unit)) syncErr,
      let cfg := context s (protect (mode i) root.generation.val ps chain) ps.isEmpty
      ∃ events final, ∃ err : Option Unit, ∃ next : Runtime,
        Prefix cfg (0#u64,0#u64) events final ∧
        events.length ≤ budget (selected (planned old o)) ∧
        tick cfg xs old o syncErr = ok
          (match err with
           | some _ => (old,0)
           | none => match syncErr with
             | some _ => (old,1)
             | none => (next,1)) ∧
        next.control.1 = i ∧ HistoryFeedback.Valid next.schedule ∧
        ∀ g : K, (g,false) ∈ probes → ∀ (state : Values) (t : Trace) (q : Query t),
          HistoryValid state (((needed g.val (remaining events log)).filter
            (intersects q)).map Segment.rows) t ↔
          PersistCollections.BPlusTree.Cow.Sessions.MVCC.Valid state
            (run state ((bs.filter (fun b => decide (g.val ≤ b.base))).flatMap Batch.edits)) t

theorem walkedSweep (old : Runtime) (valid : HistoryFeedback.Valid old.schedule)
    (o : Observation) (go : enabled (planned old o))
    {get} {pin root : Node} {bs log} (done : HistoryLinks.walk get pin.generation root =
      some (pin,(bases bs pin).reverse))
    (path : HistoryRounds.Timeline pin.generation log (HistoryBlocks.journal (bs.map build)))
    {probes pins low} (scan : HistoryPins.Scan probes pins low)
    (floor : pin.generation.val = HistoryPins.oldest low root.generation.val)
    (ps : List Nat) (perm : pins.Perm ps) :
    SweepSpec old o get pin root bs log probes ps := by
  obtain ⟨i,s,choice,call,_,execute⟩ := HistoryAdaptiveConflicts.conflicts old valid o go
    root.generation scan ps perm _ (HistoryLinks.walk_spec _ _ _ _ _ done).2.1
  refine ⟨_,i,s,done,choice,call,?_⟩
  intro xs syncErr
  obtain ⟨events,final,err,next,prior,_,b,result,m,v,_,check⟩ := execute xs syncErr
  refine ⟨events,final,err,next,prior,b,result,m,v,?_⟩
  intro g busy state t q
  have le : pin.generation.val ≤ g.val := by
    rw [floor,HistoryPins.low scan]
    exact watermark_le _ _ _ ((HistoryPins.membership scan g).mpr busy)
  rw [check g busy log (covers path le) state t q,
    ← HistoryRounds.later _ _ le log,HistoryRounds.replay path,HistoryRounds.later _ _ le,
    HistoryBlocks.flatten_run,HistoryBlocks.replay,HistoryBuckets.replay]

theorem publishedSweep (old : Runtime) (valid : HistoryFeedback.Valid old.schedule)
    (o : Observation) (go : enabled (planned old o))
    {get pin root bs log} (published : Published get pin root bs)
    (path : HistoryRounds.Timeline pin.generation log (HistoryBlocks.journal (bs.map build)))
    {probes pins low} (scan : HistoryPins.Scan probes pins low)
    (floor : pin.generation.val = HistoryPins.oldest low root.generation.val)
    (ps : List Nat) (perm : pins.Perm ps) :
    SweepSpec old o get pin root bs log probes ps :=
  walkedSweep old valid o go (exact_walk published) path scan floor ps perm

-- The writer supplies packed bytes, not a hypothesis about decoding them.
def disk (arenas : Nat → Bytes) :=
  HistoryHeader.layout HistoryWords.fields (HistoryWords.format HistoryTable.previous) arenas

inductive Written (arenas : Nat → Bytes) (pin : Node) : Node → List Batch → Prop where
  | start (older : List Batch) (past : ∀ b ∈ older, b.base < pin.generation.val) :
      Written arenas pin pin older
  | append {prev bs} (prior : Written arenas pin prev bs) (root : Node) (b : Batch)
      (base : b.base = prev.generation.val)
      (link : HistoryLinks.ValidLink pin.generation root prev)
      (pre post : Bytes) (size : K) (crc : Std.U32)
      (stored : arenas root.arena.val = pre ++
        HistoryFooter.encode (HistoryWords.format HistoryTable.previous)
          (HistoryHeader.pack HistoryWords.fields ⟨prev,size,crc⟩) ++ post)
      (pos : root.address.val = pre.length + 52) :
      Written arenas pin root (bs ++ [b])

theorem placedBytes {arenas pin root bs} (written : Written arenas pin root bs) :
    HistoryFooter.Placed (disk arenas) pin root bs := by
  induction written with
  | start older past => exact .start older past
  | append _ root b base link pre post size crc stored pos ih =>
    exact HistoryHeader.publish ih root b base link pre post size crc stored pos

theorem byteSweep (old : Runtime) (valid : HistoryFeedback.Valid old.schedule)
    (o : Observation) (go : enabled (planned old o))
    {arenas pin root bs log}
    (written : Written arenas pin root bs)
    (path : HistoryRounds.Timeline pin.generation log (HistoryBlocks.journal (bs.map build)))
    {probes pins low} (scan : HistoryPins.Scan probes pins low)
    (floor : pin.generation.val = HistoryPins.oldest low root.generation.val)
    (ps : List Nat) (perm : pins.Perm ps) :
    SweepSpec old o (HistoryWords.fetch HistoryTable.crc arenas) pin root bs log probes ps :=
  walkedSweep old valid o go (HistoryTable.read_old (placedBytes written)) path scan floor ps perm

end PersistCollectionsProofKernel.HistoryPublishedSweep
