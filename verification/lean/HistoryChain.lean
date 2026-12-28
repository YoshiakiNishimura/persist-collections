import HistoryFidelity

namespace PersistCollectionsProofKernel.HistoryChain
open HistoryLinks (Node ValidLink walk)
open HistoryBuckets (Batch)

-- Only links newer than the pinned node must remain readable.
inductive Published (get : Node → Option Node) (pin : Node) :
    Node → List Batch → Prop where
  | start (older : List Batch)
      (past : ∀ b ∈ older, b.base < pin.generation.val) : Published get pin pin older
  | step {prev bs} (prior : Published get pin prev bs) (root : Node) (b : Batch)
      (base : b.base = prev.generation.val)
      (link : ValidLink pin.generation root prev) (read : get root = some prev) :
      Published get pin root (bs ++ [b])

def bases (bs : List Batch) (pin : Node) :=
  (bs.map Batch.base).filter (fun n => decide (pin.generation.val ≤ n))

theorem exact_walk {get pin root bs} (path : Published get pin root bs) :
    walk get pin.generation root = some (pin,(bases bs pin).reverse) := by
  induction path with
  | start older past =>
    have empty : bases older pin = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro n mem
      obtain ⟨b,h,rfl⟩ := List.mem_map.mp mem
      simp [Nat.not_le.mpr (past b h)]
    rw [walk,empty]; simp
  | step prior root b base link read ih =>
    have low := link.2.1
    have high := low.trans_lt link.2.2.1
    rw [walk,ite_eq_right (Nat.not_lt.mpr high.le),ite_eq_right (Nat.ne_of_gt high),read]
    simp [link,ih,bases,base,low]

open PersistCollections.BPlusTree.Cow.Sessions (Values run)
open PersistCollections.BPlusTree.Cow.Sessions.MVCC
open HistoryFidelity (Codec Stored write read stream)
open HistoryHolders (Probes Covered live)
open HistoryRequests (Track plan extend)
open HistoryBuckets (build)

theorem conflict {get pin root bs} (published : Published get pin root bs)
    {floor retained}
    (path : HistoryRounds.Timeline floor retained (HistoryBlocks.journal (bs.map build)))
    {xs pins o a d now} (scan : HistoryPins.Scan xs pins o) (ps : Probes a xs d)
    (covered : Covered a xs) (eq : floor.val = HistoryPins.oldest o now)
    (held : live d pin.generation) (s : Values) (t : Trace)
    {ranges points} (tr : Track t.reads ranges points)
    {Bytes} (c : Codec Bytes) (file : Nat → Nat → Bytes)
    (stored : ∀ k, touches t k → Stored c file k s
      (bs.filter (fun b => decide (pin.generation.val ≤ b.base)))) :
    ∃ chain, walk get pin.generation root = some (pin,chain) ∧
      chain.Pairwise (· > ·) ∧
      (HistoryNet.Check (plan tr) (extend points t.edits)
        (fun k => read c (chain.map fun n => file n k)) ↔
      Valid s (run s ((bs.filter (fun b => decide (pin.generation.val ≤ b.base))).flatMap
        Batch.edits)) t) := by
  have done := exact_walk published
  refine ⟨_,done,(HistoryLinks.walk_spec _ _ _ _ _ done).2.1,?_⟩
  apply HistoryFidelity.conflict bs path scan ps covered eq held s t tr c
  intro k hk
  rw [List.map_reverse,← stream (stored k hk)]
  unfold bases
  rw [List.filter_map]; rfl

end PersistCollectionsProofKernel.HistoryChain
