import SessionAdapter

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.PointGet
open PersistCollectionsProofKernel.SessionCache
open PersistCollectionsProofKernel.SessionRead

variable {p b : Nat} {α : Type}

structure Snapshot (α : Type) where
  bytes : Nat → Bytes
  size : Bytes → Nat
  decode : Bytes → Option α

def Snapshot.read (d : Snapshot α) (a n : Nat) :=
  (sized d.size (d.bytes a) n).bind fun pair =>
    (d.decode pair.1).map fun page => (page,pair.2)

structure Payload (α : Type) (p b : Nat) where
  pool : Pool p b
  entries : Nat → Option (α × Nat)

def Payload.Sound (c : Payload α p b) (d : Snapshot α) :=
  ∀ i, (c.entries i).map Prod.snd = c.pool.charges i ∧
    ∀ v, c.entries i = some v → d.read i 0 = some v

def Payload.empty : Payload α p b :=
  ⟨⟨[],fun _ => none,by simp [aligned],by simp [bounded,sizes]⟩,fun _ => none⟩

theorem emptySound (d : Snapshot α) : (Payload.empty (p := p) (b := b)).Sound d := by
  simp [Payload.Sound,Payload.empty]

def Payload.insert (c : Payload α p b) (a : Nat) (v : α × Nat) : Payload α p b :=
  let next := c.pool.offer a v.2
  ⟨next,fun i => if i ∈ next.keys then (if i = a then some v else c.entries i) else none⟩

variable {c : Payload α p b} {d : Snapshot α}

theorem insertSound (h : c.Sound d) (miss : c.entries a = none)
    (read : d.read a 0 = some v) : (c.insert a v).Sound d := by
  have absent : c.pool.charges a = none := by rw [← (h a).1,miss]; rfl
  intro i
  by_cases mem : i ∈ (c.pool.offer a v.2).keys
  · simp only [Payload.insert,ite_eq_left mem]
    unfold Pool.offer at mem ⊢
    split at mem
    next guard =>
      rw [dite_eq_left guard]
      by_cases eq : i = a
      · subst i; simp [read]
      · have kept := (trimSpec (evictions p b v.2 (sizes c.pool.charges c.pool.keys))
            c.pool.keys c.pool.charges c.pool.valid).2 i
        simp only [List.mem_append,List.mem_singleton,eq,or_false] at mem
        simp only [ite_eq_right eq,kept mem]
        exact h i
    next guard =>
      have ne : i ≠ a := fun e => (c.pool.valid.2 a).mpr (e ▸ mem) absent
      rw [dite_eq_right guard,ite_eq_right ne]
      exact h i
  · have gone := (c.pool.offer a v.2).valid.2 i
    have noneLeft : (c.pool.offer a v.2).charges i = none := by
      by_contra ht
      exact mem (gone.mp ht)
    simp [Payload.insert,mem,noneLeft]

structure Request where
  address : Nat
  count : Nat
  small : count ≤ 512
  admit : Bool

def fetch (d : Snapshot α) (c : Payload α p b) (r : Request) :=
  match c.entries r.address with
  | some v => (some v,c)
  | none =>
    match d.read r.address r.count with
    | none => (none,c)
    | some v => (some v,if r.admit then c.insert r.address v else c)

theorem fetchSpec (h : c.Sound d) (r : Request) :
    (fetch d c r).1 = d.read r.address r.count ∧ (fetch d c r).2.Sound d := by
  have same : d.read r.address r.count = d.read r.address 0 :=
    cacheHit d.size (d.bytes r.address) d.decode r.count 0 r.small (by decide)
  unfold fetch
  cases e : c.entries r.address with
  | some v => exact ⟨(same.trans ((h _).2 v e)).symm,h⟩
  | none =>
    cases read : d.read r.address r.count with
    | none => exact ⟨rfl,h⟩
    | some v =>
      cases hr : r.admit
      · exact ⟨rfl,h⟩
      · exact ⟨rfl,insertSound h e (same.symm.trans read)⟩

def replay (d : Snapshot α) (c : Payload α p b) :
    List Request → List (Option (α × Nat)) × Payload α p b
  | [] => ([],c)
  | r::rs =>
    let step := fetch d c r
    let rest := replay d step.2 rs
    (step.1 :: rest.1,rest.2)

theorem replaySpec (h : c.Sound d) (rs : List Request) :
    (replay d c rs).1 = rs.map (fun r => d.read r.address r.count) ∧
      (replay d c rs).2.Sound d := by
  induction rs generalizing c with
  | nil => exact ⟨rfl,h⟩
  | cons r rs ih =>
    obtain ⟨eq,valid⟩ := fetchSpec h r
    obtain ⟨tail,final⟩ := ih valid
    exact ⟨by simp only [replay,eq,tail,List.map_cons],final⟩

theorem rejected {v : α × Nat} (h : c.Sound d) (miss : c.entries a = none)
    (reject : p = 0 ∨ b < v.2) : c.insert a v = c := by
  have unchanged : c.pool.offer a v.2 = c.pool := by
    unfold Pool.offer
    split
    · omega
    · rfl
  unfold Payload.insert
  rw [unchanged]
  have eq : (fun i => if i ∈ c.pool.keys then
      (if i = a then some v else c.entries i) else none) = c.entries := by
    funext i
    have domain := c.pool.valid.2 i
    rw [← (h i).1] at domain
    by_cases mem : i ∈ c.pool.keys
    · have ne : i ≠ a := by
        intro e
        subst i
        exact domain.mpr mem (by simp [miss])
      simp [mem,ne]
    · cases e : c.entries i with
      | none => simp [mem]
      | some w => exact False.elim (mem (domain.mp (by simp [e])))
  dsimp only
  rw [eq]

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.PointGet
