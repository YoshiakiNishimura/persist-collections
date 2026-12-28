import HistoryPublishedSweep
import HistoryRetry

namespace PersistCollectionsProofKernel.HistoryRetrySweep
open HistoryPublishedSweep HistoryChain HistoryFeedback HistoryPlannedSweep
open HistoryBuckets (Batch build)
open HistoryLinks (Node)

-- Chain is chronological, while Published grows at its right endpoint.
-- Both witnesses refer to the same final disk, including unfinished tails.
theorem extend {disk wire c s x root bs ds} {pin : Node}
    (chain : HistoryDelivery.Chain disk wire c pin.generation s x root bs ds)
    {prior : List Batch}
    (path : Published (HistoryWords.fetch HistoryTable.crc disk.arena) pin x prior) :
    Published (HistoryWords.fetch HistoryTable.crc disk.arena) pin root (prior ++ bs) := by
  induction chain generalizing prior with
  | nil => simpa using path
  | cons d got link stored one tail ih =>
    have step := Published.step path _ _ stored.base.symm link (HistoryPhysical.fetch got)
    simpa only [List.append_assoc,List.singleton_append] using ih step

theorem recovered {wire c disk s} {pin : Node} {bs ds final root}
    (steps : HistoryRetry.Run wire c pin.generation disk s pin bs ds final root)
    (older : List Batch) (past : ∀ b ∈ older, b.base < pin.generation.val) :
    Published (HistoryWords.fetch HistoryTable.crc final.arena) pin root (older ++ bs) :=
  extend (HistoryRetry.interleaved steps).2 (.start older past)

theorem retrySweep (old : Runtime) (valid : Valid old.schedule)
    (o : Observation) (go : enabled (planned old o))
    {wire c disk s} {pin : Node} {bs ds final root log}
    (steps : HistoryRetry.Run wire c pin.generation disk s pin bs ds final root)
    (older : List Batch) (past : ∀ b ∈ older, b.base < pin.generation.val)
    (path : HistoryRounds.Timeline pin.generation log
      (HistoryBlocks.journal ((older ++ bs).map build)))
    {probes pins low} (scan : HistoryPins.Scan probes pins low)
    (floor : pin.generation.val = HistoryPins.oldest low root.generation.val)
    (ps : List Nat) (perm : pins.Perm ps) :
    SweepSpec old o (HistoryWords.fetch HistoryTable.crc final.arena)
      pin root (older ++ bs) log probes ps :=
  publishedSweep old valid o go (recovered steps older past) path scan floor ps perm

end PersistCollectionsProofKernel.HistoryRetrySweep
