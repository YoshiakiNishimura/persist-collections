import Composition

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Persistence
open PersistCollections PersistCollections.BPlusTree PersistCollections.BPlusTree.Cow
open PersistCollections.BPlusTree.Cow.Physical

/-- Equality of the finite ID relation and the allocation cursor. No list
    equality, file position, generation counter or query result is assumed. -/
def SameVersion (a b : State) :=
  a.nextId = b.nextId ∧ ∀ r, r ∈ a.rows ↔ r ∈ b.rows

private theorem ordered_ext {xs ys : List Row} (hx : orderedRows xs) (hy : orderedRows ys)
    (same : ∀ r, r ∈ xs ↔ r ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => have := same y; simp at this
  | cons x xs ih =>
    cases ys with
    | nil => have := same x; simp at this
    | cons y ys =>
      obtain ⟨lx,tx⟩ := List.pairwise_cons.mp hx
      obtain ⟨ly,ty⟩ := List.pairwise_cons.mp hy
      have eq : x = y := by
        by_contra ne
        have xy := List.mem_cons.mp ((same x).mp (by simp))
        have yx := List.mem_cons.mp ((same y).mpr (by simp))
        exact Nat.lt_asymm (lx y (yx.resolve_left (Ne.symm ne))) (ly x (xy.resolve_left ne))
      subst y
      refine congrArg (List.cons x) (ih tx ty ?_)
      intro r
      by_cases h : r = x
      · subst r
        exact iff_of_false (fun m => Nat.lt_irrefl _ (lx x m)) (fun m => Nat.lt_irrefl _ (ly x m))
      · simpa [h] using same r

theorem version_ext {a b : State} (va : a.Valid) (vb : b.Valid) (same : SameVersion a b) :
    a = b := by
  have rows := ordered_ext va.2.2.1 vb.2.2.1 same.2
  have cursor := same.1
  cases a; cases b; simp_all

/-- Temp writes and temp-file sync cannot publish. Between atomic rename
    and directory sync a power loss may retain either name. -/
inductive Cut where
  | writing | fileSynced | renamed (kept : Bool) | directorySynced

def survivor (old fresh : State) : Cut → State
  | .writing | .fileSynced | .renamed false => old
  | .renamed true | .directorySynced => fresh

inductive Snapshot : State → Prop where
  | start : Snapshot empty
  | save {old fresh : State} {op : PersistCollections.Change} :
      Snapshot old → PersistCollections.apply old op = some fresh →
      (cut : Cut) → Snapshot (survivor old fresh cut)

theorem snapshot_valid {s : State} (h : Snapshot s) : s.Valid := by
  induction h with
  | start => exact empty_valid
  | save _ ok cut ih =>
    have fresh := apply_preserves_valid _ _ _ ih ok
    cases cut with
    | renamed kept => cases kept <;> assumption
    | _ => assumption

def version (v : View) (depth : Nat) : State :=
  ⟨v.tree.elim [] (flatten depth), v.manifest.nextId⟩

theorem represented {v : View} {tree : Root} (rep : Represents v tree) :
    version v tree.depth = ⟨tree.rows,v.manifest.nextId⟩ := by
  simp only [version, rep.1, Root.rows]
  cases tree.link <;> rfl

inductive Backend where
  | snapshot | wal | cow

/-- Observations come from the backend execution, never from a supplied
    equality to the reference answer. The COW log records callback order. -/
inductive Reads (p : Predicate) : Backend → State → List Row → Prop where
  | snapshot {s : State} (h : Snapshot s) :
      Reads p .snapshot s (restrict (rangeRows s.rows p.bounds) p)
  | wal {base live : State} {seq : Nat} {frames : List IndexRecovery.Frame}
      {cfg : Composition.Config} {cost : Composition.Costs}
      {img : Option IndexMaintenance.Postings} {out : List Row}
      (valid : base.Valid)
      (ok : (IndexRecovery.accepted seq none frames).bind (IndexRecovery.primary base) = some live)
      (read : Composition.restart cfg cost p base seq frames img = some out) :
      Reads p .wal live out
  | cow {S B R E : Type} {reader : RangeRead S Link B R E} {log : S → List Row}
      {depth : Nat} {name : String} {codec : Codec} {s next : History}
      {kind : RestartKind} {disk : Disk} {img : Image} {tree : Root} {start : S} {out : List Row}
      (run : Maintained depth name codec s img) (crash : Restart s kind disk next)
      (rep : Represents next.visible.view tree)
      (adapter : RangeVisit.Adapter reader log codec
        (img.durable.take (img.roots next.visible.number).endPos) p.bounds)
      (emitted : RangeVisit.Emits log start (range_visit reader start
        (img.roots next.visible.number).tree (decide (p.bounds.first ≤ p.bounds.last))) out) :
      Reads p .cow (version next.visible.view tree.depth) (restrict out p)

theorem specification {p : Predicate} {b : Backend} {s : State} {out : List Row}
    (h : Reads p b s out) : s.Valid ∧ out = restrict s.rows p := by
  cases h with
  | snapshot trace =>
    have valid := snapshot_valid trace
    exact ⟨valid,range_pushdown _ valid _⟩
  | wal valid ok read =>
    rw [Composition.restart_spec _ _ _ valid,ok] at read
    refine ⟨?_,(Option.some.inj read).symm⟩
    obtain ⟨ops,_,applied⟩ := Option.bind_eq_some_iff.mp ok
    exact IndexRecovery.primary_valid ops valid applied
  | cow run crash rep adapter emitted =>
    rw [represented rep]
    refine ⟨rep.2.2,?_⟩
    have restarted := run.restart crash
    have member := (recover_maintained run crash []).1.1.1
    have layout := RangeVisit.candidate_layout restarted.invariant.2 member rep adapter
    rename_i tree start rawOut
    obtain ⟨t,actual,logEq⟩ := emitted
    obtain ⟨u,raw,expected,logEq',answer⟩ :=
      RangeVisit.predicate_scan p layout rep.2.1 rep.2.2 start
    rw [actual] at expected
    cases Aeneas.Std.Result.ok_injective expected
    rw [logEq] at logEq'
    rw [List.append_cancel_left logEq']
    exact answer

theorem all_backends {p : Predicate} {a b : Backend} {x y : State} {left right : List Row}
    (one : Reads p a x left) (two : Reads p b y right) (same : SameVersion x y) :
    left = right := by
  obtain ⟨vx,hx⟩ := specification one
  obtain ⟨vy,hy⟩ := specification two
  rw [hx,hy,version_ext vx vy same]

/-- Any compatible plan on the same logical version, even with dirty
    deferred postings or stale statistics, agrees with the native read. -/
theorem composed {p : Predicate} {b : Backend} {s : State} {out : List Row}
    (h : Reads p b s out) (cfg : Composition.Config) (cost : Composition.Costs)
    {c : IndexMaintenance.Cache} (trace : IndexMaintenance.Reach s.rows c) :
    Composition.query cfg cost p s c = out := by
  obtain ⟨v,eq⟩ := specification h
  exact (Composition.query_correct v (Composition.compatible cfg cost p trace)).trans eq.symm

theorem wal_read {base live : State} {seq : Nat} {frames : List IndexRecovery.Frame}
    (valid : base.Valid)
    (ok : (IndexRecovery.accepted seq none frames).bind (IndexRecovery.primary base) = some live)
    (cfg : Composition.Config) (cost : Composition.Costs) (p : Predicate)
    (img : Option IndexMaintenance.Postings) :
    ∃ out, Composition.restart cfg cost p base seq frames img = some out ∧
      Reads p .wal live out := by
  have result := Composition.restart_spec cfg cost p valid seq frames img
  rw [ok] at result
  exact ⟨_,result,.wal valid ok result⟩

/-- Connect the version to the bytes loaded from the selected manifest.
    No logical root, successful scan, or emitted list is supplied by the caller. -/
theorem cow_read {S B R E : Type} {reader : RangeRead S Link B R E} {log : S → List Row}
    {depth : Nat} {name : String} {codec : Codec} {s next : History}
    {kind : RestartKind} {disk : Disk} {img : Image}
    (run : Maintained depth name codec s img) (crash : Restart s kind disk next)
    (p : Predicate) (tail : Bytes) (start : S)
    (adapter : RangeVisit.Adapter reader log codec
      (img.durable.take (img.roots next.visible.number).endPos) p.bounds) :
    Recent next.visible s.confirmed ∧
    ∃ v tree raw, load codec (img.durable ++ tail) (img.roots next.visible.number) = some v ∧
      Represents next.visible.view tree ∧
      RangeVisit.Emits log start (range_visit reader start (img.roots next.visible.number).tree
        (decide (p.bounds.first ≤ p.bounds.last))) raw ∧
      Reads p .cow (version v tree.depth) (restrict raw p) := by
  obtain ⟨inv,floor,loaded⟩ := recover_maintained run crash tail
  have member := inv.1.1
  obtain ⟨tree,rep⟩ := inv.2 next.visible member
  have layout := RangeVisit.candidate_layout (run.restart crash).invariant.2 member rep adapter
  have emitted := RangeVisit.visit_correct layout rep.2.1 start
  obtain ⟨v,read,eq⟩ := Option.map_eq_some_iff.mp loaded
  have same : version v tree.depth = version next.visible.view tree.depth := by
    simp only [View.contents,Prod.mk.injEq] at eq
    simp [version,eq.2.2.1,eq.2.2.2]
  refine ⟨floor,v,tree,_,read,rep,emitted,?_⟩
  rw [same]
  exact .cow run crash rep adapter emitted

/-- Format-specific encoding, with validation on the complete public file. -/
structure SnapshotCodec where
  encode : State → Bytes
  decode : Bytes → Option State
  roundtrip : ∀ s, s.Valid → decode (encode s) = some s

/-- The only torn bytes belong to a private file. Atomic publication makes
    the public name refer to a *complete* file. Missing genesis means empty. -/
def files (f : SnapshotCodec) (old fresh : State) (written : Nat) : Cut → Bytes × Bytes
  | .writing => (f.encode old, (f.encode fresh).take written)
  | .fileSynced => (f.encode old, f.encode fresh)
  | .renamed false => (f.encode old, [])
  | .renamed true | .directorySynced => (f.encode fresh, [])

theorem snapshot_read {old fresh : State} {op : PersistCollections.Change}
    (trace : Snapshot old) (step : PersistCollections.apply old op = some fresh)
    (f : SnapshotCodec) (written : Nat) (cut : Cut) (p : Predicate) :
    f.decode (files f old fresh written cut).1 = some (survivor old fresh cut) ∧
    (survivor old fresh cut = old ∨ survivor old fresh cut = fresh) ∧
    ∃ out, Reads p .snapshot (survivor old fresh cut) out := by
  have recovered := Snapshot.save trace step cut
  have whole : (files f old fresh written cut).1 = f.encode (survivor old fresh cut) := by
    cases cut with
    | renamed kept => cases kept <;> rfl
    | _ => rfl
  rw [whole,f.roundtrip _ (snapshot_valid recovered)]
  refine ⟨rfl,?_,_,.snapshot recovered⟩
  cases cut with
  | renamed kept => cases kept <;> simp [survivor]
  | _ => simp [survivor]

/-- Disks, caches and estimated work can all differ. The only cross-store
    assumption concerns the recovered finite map and cursor. -/
theorem all_plans {p : Predicate} {a b : Backend} {x y : State} {left right : List Row}
    (one : Reads p a x left) (two : Reads p b y right) (same : SameVersion x y)
    (cfgA cfgB : Composition.Config) (costA costB : Composition.Costs)
    {ca cb : IndexMaintenance.Cache}
    (ha : IndexMaintenance.Reach x.rows ca) (hb : IndexMaintenance.Reach y.rows cb) :
    Composition.query cfgA costA p x ca = Composition.query cfgB costB p y cb := by
  rw [composed one cfgA costA ha, composed two cfgB costB hb]
  exact all_backends one two same

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Persistence
