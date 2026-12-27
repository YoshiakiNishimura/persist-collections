import ReplicaAdapter

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaAdapter
open Aeneas Aeneas.Std Result ReplicaPipeline ReplicaCost
open Adaptive.TypedGraph Adaptive.TypedGraph.AdaptiveReplication
open PersistCollections RepeatedRecoveryCTL RecoveryCTL.Mode
open MigrationCTL (engine Window Phase protocol advance)
open MigrationCTL.Phase
open scoped Classical
noncomputable section

def phase (w : Window) (five : Bool) (n : Nat) : Phase :=
  let k := (before five).length
  if n = 0 then pinned
  else if n+2 < k then copying
  else if n+2 = k then validated
  else if n < k then synced
  else if n = k then switching
  else if n = k+1 then (if w.update then committed else activated)
  else cleanup

theorem visible (w : Window) (five kept : Bool) (n : Nat) :
    Replication.visible (phase w five n) kept =
      match outcome five n with
      | .Rejected => false
      | .Uncertain => kept
      | .Published => true := by
  have h : 6 ≤ (before five).length := by cases five <;> decide
  simp only [phase,outcome]
  split_ifs <;> first | rfl | omega

/-- A completed prefix of the adapter corresponds to an actual reachable
    protocol state, including the acknowledgement at committed. -/
theorem reachable {c q w last} (h : History c q (w,pinned,running) last) (p : Phase)
    (legal : (p = committed → w.update = true) ∧ (p = activated → w.update = false)) :
    ∃ v, History c q (w,p,running) v := by
  have step : ∀ i j, advance w i = some j → (∃ v, History c q (w,i,running) v) →
      ∃ v, History c q (w,j,running) v := by
    rintro i j e ⟨v,t⟩
    have mem : ∀ r, r ∈ (protocol w).phases := by intro r; cases r <;> simp [protocol]
    exact ⟨_,History.localStep t (RecoveryCTL.canAdvance (protocol w) i j (mem i) (mem j) e)⟩
  have a := step pinned copying rfl ⟨_,h⟩
  have b := step copying validated rfl a
  have d := step validated synced rfl b
  have e := step synced switching rfl d
  have f := step switching (if w.update then committed else activated) rfl e
  cases p with
  | pinned => exact ⟨_,h⟩
  | copying => exact a
  | validated => exact b
  | synced => exact d
  | switching => exact e
  | activated => simpa [legal.2 rfl] using f
  | committed => simpa [legal.1 rfl] using f
  | cleanup => exact step _ cleanup (by cases w.update <;> rfl) f

theorem atCut {c q w last} (h : History c q (w,pinned,running) last) (five kept : Bool) (n : Nat) :
    let p := phase w five n
    ∃ v, History c q (w,p,running) v ∧
      Above (MigrationCTL.version w (Replication.chosen p kept)) v ∧
      AG engine (w,p,recovered (Replication.chosen p kept)) (guarantee engine v) := by
  intro p
  have legal : (p = committed → w.update = true) ∧ (p = activated → w.update = false) := by
    simp only [p,phase]
    split_ifs <;> simp_all
  obtain ⟨v,t⟩ := reachable h p legal
  exact ⟨v,t,restartSafety t kept⟩

open Planner.Folding (source)
open Planner (limit)
def back (a b : Bytes) :=
  comparisons (a.drop (common a b)).reverse (b.drop (common a b)).reverse

def input (r : Raw) (a b base : Bytes) (chunks : List (Bytes × Bytes)) (five : Bool)
    (prev : Option (N × N)) : Raw :=
  { r with
    size := cap b.length, width := if five then 5#u64 else 3#u64,
    front := comparisons a b, back := back a b,
    base := if base.isEmpty then none else some (cap base.length),
    baseFront := comparisons base b, baseBack := back base b,
    pagesSame := chunks.map (fun (x,y) => decide (x=y)),
    previous := prev.map fun (x,y) => (cap x.val,cap y.val) }

def success : replica.Outcome → Bool | .Published => true | _ => false

theorem fits64 (i : N) : i.val ≤ limit := by
  have h := i.hBounds
  change i.val < 2^System.Platform.numBits at h
  unfold limit
  rcases System.Platform.numBits_eq with e|e <;> rw [e] at h <;> omega

theorem spanLaw (obs : Raw) (prev : Option (N × N)) (l z e d : N)
    (hp : obs.previous = prev.map fun (i,j) => (cap i.val,cap j.val))
    (hl : l.val = (obs.front.takeWhile id).length)
    (hz : z.val = (obs.back.takeWhile id).length)
    (le : l.val ≤ e.val) (endAt : e.val = obs.size.val-z.val)
    (hd : d.val = min obs.size.val (extent l e prev)) (n : Nat) :
    let s := observed obs n
    s.span.val = e.val-l.val ∧ s.laterPatch.val = max s.delta.val d.val := by
  have lead : (leading obs.front 0#u64).val = l.val := by
    rw [leadingLength,← hl]; simp [min_eq_right (fits64 l)]
  have tail : (leading obs.back 0#u64).val = z.val := by
    rw [leadingLength,← hz]; simp [min_eq_right (fits64 z)]
  have ds := fits64 d
  have sz := Planner.bound obs.size
  have ed : l.val + (obs.size.val-l.val-z.val) = e.val := by omega
  simp only [observed,assemble,lead,tail,hp,ed,cap,UScalar.ofNatCore_val_eq]
  rcases prev with _|⟨i,j⟩
  · simp only [Option.map_none,extent] at *
    split <;> omega
  · simp only [Option.map_some,extent,cap,UScalar.ofNatCore_val_eq,min_eq_right (fits64 i),
      min_eq_right (fits64 j)] at *
    split <;> omega

theorem ioEndToEnd (r : Raw) (a b base : Bytes) (u v : N)
    (ha : u.val=a.length) (hb : v.val=b.length)
    (chunks : List (Bytes × Bytes)) (five : Bool) (prev : Option (N × N))
    (active : Layout) (pending : Option Layout) (n : Nat) :
    let obs := input r a b base chunks five prev
    let c : Control := ⟨active,pending⟩
    ∃ l z e d, replica.matched source (a.zip b) = ok l ∧
      replica.matched source ((a.drop l.val).reverse.zip (b.drop l.val).reverse) = ok z ∧
      replica.bounds u v l z = ok (some (l,e)) ∧
      replica.drift v l e prev = ok d ∧ d.val = min b.length (extent l e prev) ∧
      l.val = (obs.front.takeWhile id).length ∧ z.val = (obs.back.takeWhile id).length ∧
      (∀ k, (observed obs k).span.val = e.val-l.val ∧
        (observed obs k).laterPatch.val = max (observed obs k).delta.val d.val) ∧
      a.take l.val ++ (b.take e.val).drop l.val ++ a.drop (a.length-z.val) = b ∧
      ∃ space : K, space.val = min (min limit (r.blocks.val*r.blockSize.val)-r.reserve.val) r.ceiling.val ∧
      let t := roundMarket active obs space
      ((∀ y, ¬fits t y) ∧ ∀ result, execute active obs pending result = ok (c,false)) ∨
      (∃ q : Forecast, (∀ y, fits t y → Wins t q.winner y) ∧
        q.staging (choose c q).active ≤ q.space ∧
        replica.publish device (n,[]) five =
          ok (outcome five n,n-((before five).length+2),
             (before five ++ [replica.Barrier.SyncParent,replica.Barrier.Retire]).take (n+1)) ∧
        execute active obs pending (success (outcome five n)) =
          ok ((if success (outcome five n) then choose c q else c),true) ∧
        Readable c q ∧
        ∀ w last, History c q (w,pinned,running) last → ∀ kept : Bool,
        let p := phase w five n
        ∃ bound, History c q (w,p,running) bound ∧
          Above (MigrationCTL.version w (Replication.chosen p kept)) bound ∧
          AG engine (w,p,recovered (Replication.chosen p kept)) (guarantee engine bound)) := by
  intro obs c
  obtain ⟨l,z,e,left,right,ok',lv,zv,le,_,_,ee,rebuild⟩ := edit a b u v ha hb
  obtain ⟨d,run,dv⟩ := drift v l e prev
  rw [hb] at dv
  rw [lv] at zv
  obtain ⟨space,capacity,plans⟩ := endToEnd active obs pending
  refine ⟨l,z,e,d,left,right,ok',run,dv,lv,zv,?_,rebuild,space,capacity,?_⟩
  · have size : obs.size.val = b.length := min_eq_right (hb ▸ fits64 v : b.length ≤ limit)
    exact spanLaw obs prev l z e d rfl lv zv le (by rw [size,ee]) (by rw [size,dv])
  rcases plans with reject | ⟨q,_,_,best,_,fit,execute',_,read,_⟩
  · exact .inl reject
  · exact .inr ⟨q,best,fit,publication five n,execute' _,read,
      fun _ _ h kept => atCut h five kept n⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaAdapter
