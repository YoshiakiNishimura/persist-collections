import ReplicaStorage
import ReplicaVote

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaNamespace
open Aeneas Aeneas.Std Result
open ReplicaStorage (Entry)
open Planner.Folding (source)
open Adaptive.TypedGraph Adaptive.TypedGraph.AdaptiveReplication
open PersistCollections RepeatedRecoveryCTL RecoveryCTL.Mode
open MigrationCTL (Side engine)
open ReplicationUnits (Data Packed)
open Replication (chosen bundle)
open scoped Classical
noncomputable section

variable {T : Type}

/-- Canonical generation directories after initial publication. Temporary
    names and lock files have already been excluded. A missing retirement
    leaves all entries intact. Enumeration order is unconstrained. -/
inductive Live : Nat → List (Entry T) → Prop where
  | initial (x : Entry T) (one : x.1.val = 1) : Live 1 [x]
  | publish {n xs} (prior : Live n xs) (x : Entry T) (fresh : x.1.val = n+1) :
      Live (n+1) (x :: xs)
  | retire {n xs} (prior : Live n xs) (i : Nat) (old : i < n) :
      Live n (xs.filter fun x => decide (x.1.val ≠ i))
  | enumerate {n xs ys} (prior : Live n xs) (order : xs.Perm ys) : Live n ys

theorem invariant {n} {xs : List (Entry T)} (h : Live n xs) :
    (xs.map Prod.fst).Nodup ∧ (∀ x ∈ xs, x.1.val ≤ n) ∧
    ∃ x ∈ xs, x.1.val = n ∧ ∀ y ∈ xs, y ≠ x → y.1.val < n := by
  induction h with
  | initial x one => simp [one]
  | @publish n xs prior x fresh ih =>
    obtain ⟨nd,le,_⟩ := ih
    have bound : ∀ y ∈ xs, y.1.val < n+1 := fun y hy => Nat.lt_succ_of_le (le y hy)
    have absent : x.1 ∉ xs.map Prod.fst := by
      intro mem
      obtain ⟨y,hy,eq⟩ := List.mem_map.mp mem
      have := bound y hy
      rw [eq,fresh] at this
      exact lt_irrefl _ this
    refine ⟨List.nodup_cons.mpr ⟨absent,nd⟩,?_,x,.head _,fresh,?_⟩
    · intro y mem
      rcases List.mem_cons.mp mem with rfl|m
      · exact fresh.le
      · exact (bound y m).le
    · intro y mem ne
      exact bound y ((List.mem_cons.mp mem).resolve_left ne)
  | @retire n xs prior i old ih =>
    obtain ⟨nd,le,x,mem,id,lt⟩ := ih
    refine ⟨nd.sublist ((List.filter_sublist).map _),?_,x,?_,id,?_⟩
    · exact fun y hy => le y (List.mem_filter.mp hy).1
    · exact List.mem_filter.mpr ⟨mem,decide_eq_true (by omega)⟩
    · exact fun y hy => lt y (List.mem_filter.mp hy).1
  | enumerate prior order ih =>
    obtain ⟨nd,le,x,mem,id,lt⟩ := ih
    exact ⟨(order.map _).nodup_iff.mp nd,fun y hy => le y (order.mem_iff.mpr hy),
      x,order.mem_iff.mp mem,id,fun y hy => lt y (order.mem_iff.mpr hy)⟩

/-- The generation counter is independent of the logical revision.
    Rename can survive an interrupted parent sync. Retirement may have
    succeeded only once the new name is durable. -/
def cut (xs : List (Entry T)) (x : Entry T) (n : Nat)
    (p : MigrationCTL.Phase) (kept removed : Bool) :=
  if Replication.visible p kept then
    if p = .cleanup ∧ removed then
      (x::xs).filter fun y => decide (y.1.val ≠ n)
    else x::xs
  else xs

theorem atCut {n} {xs : List (Entry T)} (prior : Live n xs)
    (x : Entry T) (fresh : x.1.val = n+1)
    (p : MigrationCTL.Phase) (kept removed : Bool) :
    Live (if Replication.visible p kept then n+1 else n) (cut xs x n p kept removed) := by
  unfold cut
  split
  · have next := Live.publish prior x fresh
    split
    · exact Live.retire next n (by omega)
    · exact next
  · exact prior

/-- Initial creation has no prior generation. -/
theorem empty : replica.newest source ([] : List (Entry T)) = ok none :=
  ReplicaStorage.newest []

/-- A successful complete enumeration can contain irrelevant private files
    in arbitrary positions among the canonical generation directories. -/
inductive Name (T : Type) where
  | lock
  | staging
  | generation (g : Entry T)

def publicEntries : List (Name T) → List (Entry T)
  | [] => []
  | .lock :: rest | .staging :: rest => publicEntries rest
  | .generation x :: rest => x :: publicEntries rest

abbrev Word := ReplicaStorage.Word
variable (five : T → Bool)
def inspect : Option Bool → List Word → List (Name T) → Result (Option (List (Entry T)))
  | _, _, [] => ok (some [])
  | policy,seen, item::rest => do
    let info : Bool × Bool × Option (Entry T) := match item with
      | .lock => (true,false,none)
      | .staging => (false,true,none)
      | .generation g => (false,false,some g)
    let (lock,temp,entry) := info
    let same := entry.any fun x => decide (policy = none ∨ policy = some (five x.2))
    let unique := entry.any fun x => decide (x.1 ∉ seen)
    let action ← replica.classify lock temp entry.isSome entry.isSome same unique
    match action,entry with
    | .Skip,_ => inspect policy seen rest
    | .Admit,some x => do
      let tail ← inspect (some (five x.2)) (x.1::seen) rest
      ok (tail.map (x :: ·))
    | _,_ => ok none

def valid : Option Bool → List Word → List (Entry T) → Prop
  | _,_,[] => True
  | p,seen,x::xs => (p = none ∨ p = some (five x.2)) ∧ x.1 ∉ seen ∧
      valid (some (five x.2)) (x.1::seen) xs

theorem scan (policy : Option Bool) (seen : List Word) (items : List (Name T)) :
    inspect five policy seen items = ok (if valid five policy seen (publicEntries items)
      then some (publicEntries items) else none) := by
  induction items generalizing policy seen with
  | nil => simp [inspect,publicEntries,valid]
  | cons item rest ih =>
    cases item with
    | lock => simp [inspect,publicEntries,replica.classify]; exact ih policy seen
    | staging => simp [inspect,publicEntries,replica.classify]; exact ih policy seen
    | generation x =>
      by_cases p : policy = none ∨ policy = some (five x.2) <;>
        by_cases h : x.1 ∈ seen <;>
        simp [inspect,replica.classify,publicEntries,valid,p,h,ih]

theorem validIff (p : Option Bool) (seen : List Word) (xs : List (Entry T)) :
    valid five p seen xs ↔ (xs.map Prod.fst).Nodup ∧
      (∀ x ∈ xs, x.1 ∉ seen) ∧
      ∃ width, (p = none ∨ p = some width) ∧ (∀ x ∈ xs, five x.2 = width) := by
  induction xs generalizing p seen with
  | nil => cases p <;> simp [valid]
  | cons x xs ih =>
    rw [valid,ih,List.map_cons,List.nodup_cons]
    constructor
    · rintro ⟨hp,absent,⟨nd,disj,w,hw,uniform⟩⟩
      have eq : five x.2 = w := by simpa using hw
      subst w
      refine ⟨⟨?_,nd⟩,?_,_,hp,?_⟩
      · intro mem
        obtain ⟨y,hy,ey⟩ := List.mem_map.mp mem
        exact disj y hy (by simp [ey])
      · intro y hy
        rcases List.mem_cons.mp hy with rfl|m
        · exact absent
        · exact fun h => disj y m (.tail _ h)
      · intro y hy
        rcases List.mem_cons.mp hy with rfl|m
        · rfl
        · exact uniform y m
    · rintro ⟨⟨absent,nd⟩,disj,w,hp,uniform⟩
      have eq := uniform x (.head _)
      refine ⟨by rw [eq]; exact hp,disj x (.head _),nd,?_,w,by simp [eq],?_⟩
      · intro y hy mem
        rcases List.mem_cons.mp mem with e|m
        · exact absent (List.mem_map.mpr ⟨y,hy,e⟩)
        · exact disj y (.tail _ hy) m
      · exact fun y hy => uniform y (.tail _ hy)

theorem accepted {n} (items : List (Name T)) (live : Live n (publicEntries items))
    (width : Bool) (uniform : ∀ x ∈ publicEntries items, five x.2 = width) :
    inspect five none [] items = ok (some (publicEntries items)) := by
  rw [scan,ite_eq_left]
  exact (validIff _ _ _ _).mpr ⟨(invariant live).1,by simp,width,.inl rfl,uniform⟩

theorem restart {c q w p last} (h : History c q (w,p,running) last)
    {n} {xs : List (Entry T)} (prior : Live n xs)
    (x : Entry T) (fresh : x.1.val = n+1) (kept removed : Bool)
    (items : List (Name T)) (order : (cut xs x n p kept removed).Perm (publicEntries items))
    (width : Bool) (uniform : ∀ y ∈ publicEntries items, five y.2 = width)
    (attrs : Side → Data) (ctx : Side → AdaptiveReplication.Context)
    (g : Packed (layout (ctx (chosen p kept)) (survivor c q (chosen p kept)))
      (bundle w n attrs (chosen p kept)))
    (manifest : ReplicaVote.Concrete g.image.manifest) (parts : ReplicaVote.Bodies g.image.bodies) :
    let side := chosen p kept
    let v := MigrationCTL.version w side
    let ys := publicEntries items
    inspect five none [] items = ok (some ys) ∧
    ∃ target ∈ ys,
      let debris := (ys.filter fun y => decide (y ≠ target)).map fun y => y.1.val
      replica.newest source ys = ok (some target) ∧
      target.1.val = (if Replication.visible p kept then n+1 else n) ∧
      ReplicaVote.readHead target.1.val debris g manifest parts v.number = ok (some (attrs side,v)) ∧
      v.value.Valid ∧ Above v last ∧
      AG engine (w,p,recovered side) (guarantee engine last) := by
  intro side v ys
  have live := Live.enumerate (atCut prior x fresh p kept removed) order
  refine ⟨accepted five items live width uniform,?_⟩
  obtain ⟨_,_,target,listed,id,lt⟩ := invariant live
  have older : ∀ y ∈ ys, y ≠ target → y.1.val ≤ n ∧ y.1.val < target.1.val := by
    intro y mem ne
    have bound := lt y mem ne
    rw [id]
    exact ⟨lt_of_lt_of_le bound (by split <;> omega) |> Nat.le_of_lt_succ,bound⟩
  have read := ReplicaStorage.directoryRecovery h kept n ys target listed id older attrs ctx g
  refine ⟨target,listed,read.1,id,?_,read.2.2.1,read.2.2.2.1,(restartSafety h kept).2⟩
  rw [ReplicaVote.readHeadSpec,read.2.1]
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaNamespace
