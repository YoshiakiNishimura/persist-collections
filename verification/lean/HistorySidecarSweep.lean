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

def snapshot (s : Values) (g : K) (bs : List Batch) :=
  run s ((bs.filter (fun b => decide (b.base < g.val))).flatMap Batch.edits)

theorem fromHere {disk wire c stop s x root bs ds}
    (ch : Chain disk wire c stop s x root bs ds) (g : K) (le : g.val ≤ x.generation.val) :
    bs.filter (fun b => decide (b.base < g.val)) = [] ∧
    Chain disk wire c g s x root (recent g.val bs) ds := by
  induction ch with
  | nil => exact ⟨rfl,.nil _ _⟩
  | @cons s b x h root bs ds d got link stored one tail ih =>
    have low := le.trans_eq stored.base
    obtain ⟨empty,rest⟩ := ih (le.trans link.2.2.1.le)
    constructor
    · simp [Nat.not_lt.mpr low,empty]
    · simp only [HistoryGenerations.recent,List.filter_cons,low,decide_true,↓reduceIte]
      exact .cons d got ⟨link.1,le,link.2.2⟩ stored one rest

theorem lower {disk wire c stop s x root bs ds}
    (ch : Chain disk wire c stop s x root bs ds) (g : K)
    (boundary : g = root.generation ∨ g.val ∈ bs.map Batch.base) :
    x.generation.val ≤ g.val := by
  induction ch with
  | nil =>
    rw [boundary.resolve_right (by simp)]
  | cons _ _ link stored _ _ ih =>
    simp only [List.map_cons,List.mem_cons] at boundary
    rcases boundary with h | h | h
    · exact link.2.2.1.le.trans (ih (.inl h))
    · exact (stored.base.trans h.symm).le
    · exact link.2.2.1.le.trans (ih (.inr h))

-- Generations skipped by an arena switch are not snapshot boundaries.
theorem suffix {disk wire c stop s x root bs ds}
    (ch : Chain disk wire c stop s x root bs ds) (g : K)
    (boundary : g = root.generation ∨ g.val ∈ bs.map Batch.base) :
    ∃ y : Node, ∃ dirs : List Directory, y.generation = g ∧ (∀ dir ∈ dirs, dir ∈ ds) ∧
      Chain disk wire c g (snapshot s g bs) y root (recent g.val bs) dirs := by
  induction ch with
  | nil =>
    have eq : g = _ := boundary.resolve_right (by simp)
    exact ⟨_,[],eq.symm,fun _ h => h,.nil _ _⟩
  | @cons s b x h root bs ds d got link stored one tail ih =>
    by_cases same : g.val = b.base
    · have eq : h.prev.generation = g := UScalar.eq_of_val_eq (stored.base.trans same.symm)
      obtain ⟨empty,rest⟩ := fromHere (Chain.cons d got link stored one tail) g (by rw [eq])
      refine ⟨_,_,eq,fun _ h => h,?_⟩
      unfold snapshot
      rw [empty]
      exact rest
    · have bound : g = root.generation ∨ g.val ∈ bs.map Batch.base := by
        simpa [same] using boundary
      obtain ⟨y,dirs,eq,inside,rest⟩ := ih bound
      have lt := link.2.2.1.trans_le (lower tail g bound)
      rw [stored.base] at lt
      refine ⟨y,dirs,eq,fun z hz => List.mem_cons_of_mem _ (inside z hz),?_⟩
      simpa [snapshot,HistoryGenerations.recent,lt,Nat.not_le.mpr lt,run,List.foldl_append] using rest

-- Each publication records its predecessor, not every integer between
-- generations. A capture during a skipped generation is impossible.
inductive Registrations : K → HistoryHolders.Counts → List Batch → Prop where
  | start (g : K) : Registrations g (fun _ => 0) []
  | publish {g c bs} (prior : Registrations g c bs) (next : K) (b : Batch)
      (forward : g.val < next.val) (base : b.base = g.val) :
      Registrations next c (bs ++ [b])
  | capture {g c bs} (prior : Registrations g c bs) :
      Registrations g (HistoryHolders.add c g) bs
  | release {g c bs} (prior : Registrations g c bs) (k : K) (held : live c k) :
      Registrations g (HistoryHolders.dropOne c k) bs

theorem registered {root c bs} (reg : Registrations root c bs) :
    (∃ start, HistoryHolders.Steps start (fun _ => 0) root c) ∧
    ∀ g, live c g → g = root ∨ g.val ∈ bs.map Batch.base := by
  induction reg with
  | start n => exact ⟨⟨n,.start _ _⟩,fun _ h => False.elim (Nat.lt_irrefl 0 h)⟩
  | publish prior next b forward base ih =>
    obtain ⟨⟨start,steps⟩,bound⟩ := ih
    refine ⟨⟨start,.publish steps forward.le⟩,?_⟩
    intro g active
    right
    rw [List.map_append]
    rcases bound g active with rfl | old
    · simp [base]
    · exact List.mem_append_left _ old
  | capture prior ih =>
    obtain ⟨⟨start,steps⟩,bound⟩ := ih
    refine ⟨⟨start,.capture steps _ rfl⟩,?_⟩
    rw [HistoryHolders.acquired]
    exact fun g active => active.elim (bound g) Or.inl
  | release prior k held ih =>
    obtain ⟨⟨start,steps⟩,bound⟩ := ih
    refine ⟨⟨start,.release steps k held⟩,?_⟩
    intro g active
    apply bound g
    simp only [live,HistoryHolders.dropOne] at active ⊢
    split at active <;> omega

theorem notFuture {root c bs} (reg : Registrations root c bs) :
    ∀ g, live c g → g.val ≤ root.val := by
  induction reg with
  | start n => exact fun _ h => False.elim (Nat.lt_irrefl 0 h)
  | publish _ _ _ forward _ ih => exact fun g h => (ih g h).trans forward.le
  | capture _ ih =>
    rw [HistoryHolders.acquired]
    intro g active
    rcases active with h | rfl
    · exact ih g h
    · exact Nat.le_refl _
  | release _ k _ ih =>
    intro g active
    apply ih g
    simp only [live,HistoryHolders.dropOne] at active ⊢
    split at active <;> omega

theorem minimumMember (n : Nat) (pins : List Nat) :
    watermark n pins = n ∨ watermark n pins ∈ pins := by
  induction pins with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    change min x (watermark n xs) = n ∨ min x (watermark n xs) ∈ x::xs
    by_cases h : x ≤ watermark n xs
    · simp [min_eq_left h]
    · rw [min_eq_right (Nat.le_of_not_ge h)]
      exact ih.imp_right (List.mem_cons_of_mem _)

theorem physical (old : Runtime) (valid : HistoryFeedback.Valid old.schedule)
    (o : Observation) (go : enabled (planned old o))
    {pin root : Node} {retained} (bs : List Batch)
    (path : HistoryRounds.Timeline pin.generation retained (journal (bs.map build)))
    {xs pins low a d} (scan : HistoryPins.Scan xs pins low) (ps : Probes a xs d)
    (covered : Covered a xs) (eq : pin.generation.val = HistoryPins.oldest low root.generation.val)
    (orderedPins : List Nat) (perm : pins.Perm orderedPins)
    {disk final : Disk} {wire} (decode : disk.decode = HistoryWire.decode wire)
    (reg : Registrations root.generation a bs) (s : Values)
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
        ∀ g : K, live d g →
        ∃ y : Node, ∃ dirs : List Directory, y.generation = g ∧
        ∀ (t : Trace) {ranges points} (tr : Track t.reads ranges points),
        let gs := dirs.map (select (pick (t := t) tr))
        let bases := ((recent g.val bs).map Batch.base).reverse
        let state := snapshot s g (recent pin.generation.val bs)
        Visit (erase final events) (pick (t := t) tr) g root y bases
          (gs.reverse.map (encoded c)) ∧
        ∃ outputs, List.Forall₂ Blocks (gs.map decoded) outputs ∧
        (HistoryVisit.accepted (fun k => search (plan tr) (extend points t.edits) k k)
          g.val bases outputs ↔
          PersistCollections.BPlusTree.Cow.Sessions.MVCC.Valid state
            (run state ((recent g.val bs).flatMap Batch.edits)) t) := by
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
  have kept := survives (events := events) ch (by
    intro b hb
    have mem : b.base ∈ ns := List.mem_reverse.mpr (List.mem_map.mpr ⟨b,hb,rfl⟩)
    have livePin : pin.generation.val ∈ orderedPins := by
      apply perm.mem_iff.mp
      have lt := (HistoryLinks.walk_spec _ _ _ _ _ walk).2.2.1 _ mem
      have lowEq := eq.trans (HistoryPins.low scan root.generation.val)
      rw [lowEq]
      exact (minimumMember _ _).resolve_left (by omega)
    exact preserved prior _ (protected_live (mode i) root.generation.val pin.generation.val
      b.base orderedPins ns sorted (List.mem_reverse.mpr (List.mem_map.mpr ⟨b,hb,rfl⟩))
      livePin (of_decide_eq_true (List.mem_filter.mp hb).2)))
  refine ⟨events,counts,err,next,prior,result,?_⟩
  intro g active
  have lowG : pin.generation.val ≤ g.val := by
    rw [eq,HistoryPins.low scan]
    exact watermark_le _ _ _ ((HistoryPins.membership scan g).mpr (survivor ps covered active))
  have boundary := (registered reg).2 g (Nat.lt_of_lt_of_le active (HistoryHolders.bounds ps g).1)
  obtain ⟨y,dirs,gen,inside,rest⟩ := suffix kept g (by
    apply boundary.imp_right
    intro mem
    obtain ⟨b,hb,base⟩ := List.mem_map.mp mem
    exact List.mem_map.mpr ⟨b,List.mem_filter.mpr
      ⟨hb,decide_eq_true (lowG.trans_eq base.symm)⟩,base⟩)
  have collapse : recent g.val (recent pin.generation.val bs) = recent g.val bs := by
    unfold HistoryGenerations.recent
    rw [List.filter_filter]
    congr 1
    funext b
    by_cases h : g.val ≤ b.base
    · simp [h,lowG.trans h]
    · simp [h]
  rw [collapse] at rest
  refine ⟨y,dirs,gen,?_⟩
  intro t ranges points tr
  subst g
  exact HistoryDelivery.conflict (disk := erase final events) bs path scan ps covered eq
    (safe.decode.trans decode) active _ t tr dirs rest (fun dir mem => fit dir (inside dir mem))

end PersistCollectionsProofKernel.HistorySidecarSweep
