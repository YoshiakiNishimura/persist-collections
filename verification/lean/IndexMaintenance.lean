import HashLookup

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.IndexMaintenance
open PersistCollections SearchStrategy

inductive Policy where
  | immediate | deferred | rebuild

/-- Extensional membership of the ordered postings, addressed by ID and text. -/
abbrev Postings := Nat → String → Bool

def snapshot (rows : List Row) : Postings :=
  fun i t => decide (Row.mk i t ∈ rows)

structure Cache where
  index : Postings
  pending : List Nat

def Safe (rows : List Row) (c : Cache) :=
  ∀ i, i ∉ c.pending → c.index i = snapshot rows i

def rebuild (rows : List Row) : Cache := ⟨snapshot rows, []⟩

def flush (rows : List Row) (c : Cache) : Cache :=
  ⟨fun i => if i ∈ c.pending then snapshot rows i else c.index i, []⟩

def update (after : List Row) (c : Cache) (id : Nat) : Policy → Cache
  | .immediate => ⟨fun i => if i = id then snapshot after i else c.index i, c.pending⟩
  | .deferred => ⟨c.index, c.pending.insert id⟩
  | .rebuild => rebuild after

variable {rows after : List Row} {c : Cache} {id : Nat}

theorem flush_safe (h : Safe rows c) : Safe rows (flush rows c) := by
  intro i _
  by_cases hi : i ∈ c.pending
  · simp [flush,hi]
  · simp [flush,hi,h i hi]

def LocalEdit (rows after : List Row) (id : Nat) :=
  ∀ i, i ≠ id → snapshot rows i = snapshot after i

def touched : PersistCollections.Change → Nat
  | .insert i _ _ | .delete i => i

theorem apply_local {s next : State} {op : PersistCollections.Change}
    (ok : PersistCollections.apply s op = some next) :
    LocalEdit s.rows next.rows (touched op) := by
  cases op with
  | insert id text n =>
    simp only [PersistCollections.apply] at ok
    split at ok
    · cases ok
      intro i ne
      funext t
      simp [touched] at ne
      simp [snapshot,ne]
    · contradiction
  | delete id =>
    simp only [PersistCollections.apply] at ok
    split at ok
    · cases ok
      intro i ne
      funext t
      simp [touched] at ne
      simp [snapshot,ne]
    · contradiction

theorem update_safe (h : Safe rows c) (edit : LocalEdit rows after id) (policy : Policy) :
    Safe after (update after c id policy) := by
  intro i clean
  cases policy with
  | rebuild => rfl
  | immediate =>
    by_cases eq : i = id
    · simp [update,eq]
    · simp [update,eq,h i clean,edit i eq]
  | deferred =>
    simp [update] at clean
    exact (h i clean.2).trans (edit i clean.1)

/-- A trace may change policy or flush between arbitrary single-ID edits. -/
inductive Reach : List Row → Cache → Prop where
  | start (rs) : Reach rs (rebuild rs)
  | write {rows after : List Row} {c : Cache} {id : Nat} : Reach rows c → LocalEdit rows after id → (p : Policy) →
      Reach after (update after c id p)
  | sync {rows : List Row} {c : Cache} : Reach rows c → Reach rows (flush rows c)

theorem invariant (trace : Reach rows c) : Safe rows c := by
  induction trace with
  | start => exact fun _ _ => rfl
  | write _ edit p ih => exact update_safe ih edit p
  | sync _ ih => exact flush_safe ih

theorem apply_reachable {s next : State} {op : PersistCollections.Change} (trace : Reach s.rows c)
    (ok : PersistCollections.apply s op = some next) (policy : Policy) :
    Reach next.rows (update next.rows c (touched op) policy) :=
  .write trace (apply_local ok) policy

/-- Ordered expansion of posting IDs against the current primary rows.
    Any pending edits disable even a negative hash lookup. -/
def lookup (rows : List Row) (c : Cache) (p : Predicate) :=
  match c.pending, HashLookup.key p with
  | [], some t => rows.filter (fun (r : Row) => c.index r.id t)
  | _, _ => rows

theorem hash_correct (trace : Reach rows c) (p : Predicate) :
    restrict (lookup rows c p) p = restrict rows p := by
  unfold lookup
  split
  next t clean found =>
    apply filter_pushdown
    intro r mem hit
    have eq := HashLookup.key_sound p r t hit found
    rw [(invariant trace) r.id (by simp [clean])]
    have ht : r.text = t := by simpa using eq
    subst t
    simpa [snapshot] using mem
  next => rfl

variable (p : Predicate) (bounded : ∀ r ∈ rows, r.id ≤ maxId)

def run (cache : Cache) (path : HashLookup.Path) := match path with
  | .hash => restrict (lookup rows cache p) p
  | other => HashLookup.run p bounded other

theorem correct (trace : Reach rows c) (path : HashLookup.Path) :
    run p bounded c path = restrict rows p := by
  cases path with
  | hash => exact hash_correct trace p
  | scan => exact HashLookup.path_correct p bounded .scan
  | ordered => exact HashLookup.path_correct p bounded .ordered

theorem policies_equal {d : Cache} (a : Reach rows c) (b : Reach rows d)
    (r h r' h' : Option Nat) :
    run p bounded c (HashLookup.choose rows.length r h) =
    run p bounded d (HashLookup.choose rows.length r' h') :=
  (correct p bounded a _).trans (correct p bounded b _).symm

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.IndexMaintenance
