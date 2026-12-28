import HistoryRetrySweep

namespace PersistCollectionsProofKernel.HistorySidecarSweep
open HistorySweep HistoryDelivery HistoryFeedback HistoryPlannedSweep
open HistorySweepLoop HistoryBarrierFeedback HistoryRetention
open Maintenance.Allocator.Mutation.Recursive.HistoryGc
open HistoryPhysical (Disk Visit encoded)
open HistoryLinks (Node)
open HistoryBuckets (Batch build)
open HistoryBlocks (journal)
open HistoryGenerations (recent)
open HistoryHolders (Probes Covered live survivor)
open HistoryRequests (Track plan extend)
open HistoryIntervals (search)
open HistoryPublication (pick select Directory)
open HistoryRows (Fits)
open HistoryStream (Blocks)
open HistoryCheckedStream (decoded rows)
open PersistCollections.BPlusTree.Cow.Sessions (Values run)
open PersistCollections.BPlusTree.Cow.Sessions.MVCC
open PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection
open Aeneas Aeneas.Std Result

def erase (disk : Disk) (events : List (Option K × K)) : Disk :=
  { disk with delta := fun n => if deleted events n then none else disk.delta n }

-- Even a batch with no indexed blocks still has its own base.
theorem survives {disk wire c stop s x root bs ds events}
    (chain : Chain disk wire c stop s x root bs ds)
    (keep : ∀ b ∈ bs, deleted events b.base = false) :
    Chain (erase disk events) wire c stop s x root bs ds := by
  induction chain with
  | nil => exact .nil _ _
  | @cons s b x h root bs ds d got link stored one tail ih =>
    have kept : Stored (erase disk events) wire c s b x h :=
      { stored with data := by simp [erase,keep b (by simp),stored.data] }
    exact .cons d got link kept one (ih (fun z hz => keep z (by simp [hz])))

theorem physical (old : Runtime) (valid : HistoryFeedback.Valid old.schedule)
    (o : Observation) (go : enabled (planned old o))
    {pin root : Node} {retained} (bs : List Batch)
    (path : HistoryRounds.Timeline pin.generation retained (journal (bs.map build)))
    {xs pins low a d} (scan : HistoryPins.Scan xs pins low) (ps : Probes a xs d)
    (covered : Covered a xs) (eq : pin.generation.val = HistoryPins.oldest low root.generation.val)
    (orderedPins : List Nat) (perm : pins.Perm orderedPins)
    {disk final : Disk} {wire} (decode : disk.decode = HistoryWire.decode wire)
    (held : live d pin.generation) (s : Values)
    {c limit} (ds : List Directory)
    (steps : HistoryRetry.Run wire c pin.generation disk s pin (recent pin.generation.val bs) ds final root)
    (fit : ∀ dir ∈ ds, ∀ b ∈ dir.blocks, Fits c limit (rows b)) :
    let ns := ((recent pin.generation.val bs).map Batch.base).reverse
    ∃ i, ∃ settings : HistoryDecision.Settings,
      HistoryLinks.walk (HistoryWords.fetch HistoryTable.crc final.arena) pin.generation root =
        some (pin,ns) ∧
      model (planned old o) old.control.1 old.control.2.1 =
        some (i,code (selected (planned old o))) ∧
      configuredPlan (planned old o) root.generation = ok (settings,ordered (selected (planned old o))) ∧
      ∀ (entries : List (HistorySweepLoop.Directory.Entry Unit)) syncErr,
      let cfg := context settings (protect (mode i) root.generation.val orderedPins ns) orderedPins.isEmpty
      ∃ events counts, ∃ err : Option Unit, ∃ next : Runtime,
        Prefix cfg (0#u64,0#u64) events counts ∧
        tick cfg entries old o syncErr = ok
          (match err with
           | some _ => (old,0)
           | none => match syncErr with
             | some _ => (old,1)
             | none => (next,1)) ∧
        ∀ (t : Trace) {ranges points} (tr : Track t.reads ranges points),
        let gs := ds.map (select (pick (t := t) tr))
        Visit (erase final events) (pick (t := t) tr) pin.generation root pin ns
          (gs.reverse.map (encoded c)) ∧
        ∃ outputs, List.Forall₂ Blocks (gs.map decoded) outputs ∧
        (HistoryVisit.accepted (fun k => search (plan tr) (extend points t.edits) k k)
          pin.generation.val ns outputs ↔
          PersistCollections.BPlusTree.Cow.Sessions.MVCC.Valid s
            (run s ((recent pin.generation.val bs).flatMap Batch.edits)) t) := by
  intro ns
  obtain ⟨safe,ch⟩ := HistoryRetry.interleaved steps
  have pub := HistoryRetrySweep.recovered steps [] (by simp)
  have walk := HistoryChain.exact_walk pub
  have same : (HistoryChain.bases ([] ++ recent pin.generation.val bs) pin).reverse = ns := by
    simp [HistoryChain.bases,ns,HistoryGenerations.recent,List.filter_map,List.filter_filter]
  rw [same] at walk
  have sorted := (HistoryLinks.walk_spec _ _ _ _ _ walk).2.1
  obtain ⟨i,settings,choice,call,_,execute⟩ := HistoryAdaptiveConflicts.conflicts old valid o go
    root.generation scan orderedPins perm ns sorted
  refine ⟨i,settings,walk,choice,call,?_⟩
  intro entries syncErr
  obtain ⟨events,counts,err,next,prior,_,result,_⟩ := execute entries syncErr
  have livePin := perm.mem_iff.mp ((HistoryPins.membership scan pin.generation).mpr
    (survivor ps covered held))
  have kept := survives (events := events) ch (by
    intro b hb
    exact preserved prior _ (protected_live (mode i) root.generation.val pin.generation.val
      b.base orderedPins ns sorted (List.mem_reverse.mpr (List.mem_map.mpr ⟨b,hb,rfl⟩))
      livePin (of_decide_eq_true (List.mem_filter.mp hb).2)))
  refine ⟨events,counts,err,next,prior,result,?_⟩
  intro t ranges points tr
  exact HistoryDelivery.conflict (disk := erase final events) bs path scan ps covered eq (safe.decode.trans decode)
    held s t tr ds kept fit

end PersistCollectionsProofKernel.HistorySidecarSweep
