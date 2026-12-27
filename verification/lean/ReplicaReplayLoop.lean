import ReplicaReplay

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaStorage
open Aeneas Aeneas.Std Result
open Planner.Folding (source)
open scoped Classical
noncomputable section

/-- A private Vec has a platform byte limit. The allocator can still fail
    below that limit. This parameter may deny any individual replacement. -/
abbrev Reserve := Buffer → Size → Size → Buffer → Bool
def vecLimit : Nat := Usize.max / 2
def joined (a : Buffer) (l e : Size) (b : Buffer) :=
  a.val.take l.val ++ b.val ++ a.val.drop e.val

def replace (allow : Reserve) (a : Buffer) (l e : Size) (b : Buffer) : Bool × Buffer :=
  let bytes := joined a l e b
  if h : bytes.length ≤ vecLimit ∧ allow a l e b = true then
    (true,Slice.from bytes (h.1.trans (Nat.div_le_self _ _)))
  else (false,a)

def adapter (allow : Reserve) : replica.ReplayBuffer Buffer Buffer where
  size a := ok a.len
  replace a l e b := ok (replace allow a l e b)

abbrev EditInput := Size × Size × Word × Buffer
def encode (p : Patch) : EditInput := (p.left,p.right,p.origin,p.body)
variable (allow : Reserve) (head : Word)

/-- Only the checked end and the buffer's return flag can advance the loop. -/
def simulate : List Patch → Buffer → Word → Result (Bool × Buffer)
  | [],a,_ => ok (true,a)
  | p::ps,a,i => do
    let endOpt ← replica.replay_window a.len p.left p.right i p.origin head
    match endOpt with
    | none => ok (false,a)
    | some e =>
      let r := replace allow a p.left e p.body
      if r.1 then simulate ps r.2 p.origin else ok (false,r.2)

theorem loopSpec (ps : List Patch) (a : Buffer) (i : Word) :
    replica.replay_edits source (adapter allow) (ps.map encode) a i head =
      simulate allow head ps a i := by
  unfold replica.replay_edits
  induction ps generalizing a i with
  | nil =>
    unfold replica.replay_edits_loop
    rw [loop]
    simp [replica.replay_edits_loop.body,source,simulate]
  | cons p ps ih =>
    unfold replica.replay_edits_loop
    rw [loop]
    obtain ⟨out,run,_⟩ := replay a.len p.left p.right i p.origin head
    have step : replica.replay_edits_loop.body source (adapter allow) head
        ((p::ps).map encode) a i =
        ok (match out with
          | none => ControlFlow.done (false,a)
          | some e =>
            let r := replace allow a p.left e p.body
            if r.1 then ControlFlow.cont (ps.map encode,r.2,p.origin)
            else ControlFlow.done (false,r.2)) := by
      cases out with
      | none => simp [replica.replay_edits_loop.body,source,adapter,encode,run]
      | some e =>
        cases hr : replace allow a p.left e p.body with
        | mk b image =>
          cases b <;> simp [replica.replay_edits_loop.body,source,adapter,encode,run,hr]
    simp only [step,bind_ok,simulate,run]
    cases out with
    | none => rfl
    | some e =>
      dsimp only
      cases hr : replace allow a p.left e p.body with
      | mk b image =>
        cases b
        · rfl
        · exact ih image p.origin

/-- Success forces a valid chain, even if allocation is unreliable.
    On rejection the partial image is private and cannot be returned. -/
theorem sound (ps : List Patch) (a : Buffer) (i : Word) :
    ∃ flag b, simulate allow head ps a i = ok (flag,b) ∧
      (flag = true → Chain head a i ps b) := by
  induction ps generalizing a i with
  | nil => exact ⟨true,a,rfl,fun _ => .done _ _⟩
  | cons p ps ih =>
    obtain ⟨out,run,_⟩ := replay a.len p.left p.right i p.origin head
    simp only [simulate,run,bind_ok]
    cases out with
    | none => exact ⟨false,a,rfl,by simp⟩
    | some e =>
      dsimp only [replace]
      split
      next accepted =>
        obtain ⟨flag,b,eq,valid⟩ := ih (Slice.from (joined a p.left e p.body)
          (accepted.1.trans (Nat.div_le_self _ _))) p.origin
        refine ⟨flag,b,eq,fun yes => .step run ?_ (valid yes)⟩
        simp [joined]
      · exact ⟨false,a,rfl,by simp⟩

/-- Arithmetic acceptance with a byte limit matching Vec, not usize. -/
def accepts : Nat → Word → List Patch → Prop
  | _,_,[] => True
  | size,i,p::ps =>
    let next := p.left.val+p.body.val.length+p.right.val
    i.val < p.origin.val ∧ p.origin.val ≤ head.val ∧ p.left.val+p.right.val ≤ size ∧
    next ≤ vecLimit ∧ accepts next p.origin ps

theorem complete (ps : List Patch) (a : Buffer) (i : Word)
    (valid : accepts head a.val.length i ps) :
    ∃ b, simulate (fun _ _ _ _ => true) head ps a i = ok (true,b) := by
  induction ps generalizing a i with
  | nil => exact ⟨_,rfl⟩
  | cons p ps ih =>
    obtain ⟨gt,le,within,fit,rest⟩ := valid
    obtain ⟨out,run,missing,post⟩ := replay a.len p.left p.right i p.origin head
    cases out with
    | none => exact (missing.mp rfl ⟨gt,le,within⟩).elim
    | some e =>
      obtain ⟨eq,bound⟩ := post e rfl
      change e.val = a.val.length-p.right.val at eq
      have len : (joined a p.left e p.body).length =
          p.left.val+p.body.val.length+p.right.val := by
        simp only [joined,List.length_append,List.length_take,List.length_drop]
        omega
      simp only [simulate,run,bind_ok,replace]
      split
      next pass =>
        apply ih
        simpa [len] using rest
      next bad => exact (bad ⟨len.le.trans fit,trivial⟩).elim

theorem necessary (ps : List Patch) (a b : Buffer) (i : Word)
    (success : simulate allow head ps a i = ok (true,b)) :
    accepts head a.val.length i ps := by
  induction ps generalizing a i with
  | nil => trivial
  | cons p ps ih =>
    obtain ⟨out,run,missing,post⟩ := replay a.len p.left p.right i p.origin head
    simp only [simulate,run,bind_ok] at success
    cases out with
    | none => simp at success
    | some e =>
      obtain ⟨eq,bound⟩ := post e rfl
      obtain ⟨gt,le,within⟩ := not_not.mp (mt missing.mpr (by simp))
      change e.val = a.val.length-p.right.val at eq
      change p.left.val+p.right.val ≤ a.val.length at within
      have len : (joined a p.left e p.body).length =
          p.left.val+p.body.val.length+p.right.val := by
        simp only [joined,List.length_append,List.length_take,List.length_drop]
        omega
      dsimp only [replace] at success
      split at success
      next pass =>
        refine ⟨gt,le,within,by rw [← len]; exact pass.1,?_⟩
        have tail := ih _ _ success
        simpa [len] using tail
      next bad => simp at success

theorem exactAcceptance (ps : List Patch) (a : Buffer) (i : Word) :
    accepts head a.val.length i ps ↔
      ∃ b, replica.replay_edits source (adapter (fun _ _ _ _ => true))
        (ps.map encode) a i head = ok (true,b) := by
  simp only [loopSpec]
  exact ⟨complete head ps a i,fun ⟨b,eq⟩ => necessary _ head ps a b i eq⟩

open ReplicaAdapter ReplicaCost ReplicaPipeline
open Adaptive.TypedGraph Adaptive.TypedGraph.AdaptiveReplication
open PersistCollections RepeatedRecoveryCTL RecoveryCTL.Mode
open MigrationCTL (engine)
open Replication (chosen)

theorem replayPlan (r : Raw) (base old new : Buf) (ps : List Patch)
    (prior head : Word) (ordered : prior.val ≤ head.val)
    (run : replica.replay_edits source (adapter allow) (ps.map encode) base prior head = ok (true,old))
    (diff five : Bool) (length : ps.length ≤ if diff then 1 else 32)
    (prev : Option (N × N)) (pending : Option Layout) (n : Nat)
    (total : Word) (sum : folding.sum source ((retained base ps).map (fun x => cap x.val.length)) =
      ok (some total)) :
    let raw := {r with history := total, depth := cap (ps.length+1)}
    let active : Layout := if diff then .differential else .log
    let image := if diff then base.val else []
    let obs := input raw old.val new.val image (chunks old.val new.val) five prev
    let c : Control := ⟨active,pending⟩
    old.val = ps.foldl splice base.val ∧
    (∀ p ∈ ps, prior.val < p.origin.val ∧ p.origin.val ≤ head.val) ∧
    (∀ k, (observed obs k).depth.val = ps.length+1 ∧
      (observed obs k).retained.val = ((retained base ps).map fun x => x.val.length).sum) ∧
    ∃ space, let t := roundMarket active obs space
      ((∀ y, ¬fits t y) ∧ ∀ result, execute active obs pending result = ok (c,false)) ∨
      (∃ q : Forecast, (∀ y, fits t y → Wins t q.winner y) ∧ Readable c q ∧
        ∀ w last, History c q (w,MigrationCTL.Phase.pinned,running) last → ∀ kept : Bool,
        let p := phase w five n
        ∃ bound, History c q (w,p,running) bound ∧
          Above (MigrationCTL.version w (chosen p kept)) bound ∧
          AG engine (w,p,recovered (chosen p kept)) (guarantee engine bound)) := by
  rw [loopSpec] at run
  obtain ⟨flag,b,h,cert⟩ := sound allow head ps base prior
  rw [run,Result.ok.injEq] at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  exact storedPlan r base _ new ps prior head ordered (cert rfl) diff five length prev pending n total sum


/-- Successful per-entry validation pushes exactly one payload per entry.
    Keep the manifest and payloads separate until the actual tail zip. -/
structure Header where
  left : Size
  right : Size
  origin : Word

def attach (h : Header) (b : Buffer) : Patch := ⟨h.left,h.right,h.origin,b⟩

def loadAll (read : Nat → Header → Option Buffer) : Nat → List Header → Option (List Buffer)
  | _,[] => some []
  | n,h::hs => do
    let b ← read n h
    let bs ← loadAll read (n+1) hs
    return b::bs

theorem paired (read : Nat → Header → Option Buffer) (hs : List Header)
    (bs : List Buffer) (n : Nat) (loaded : loadAll read n hs = some bs) :
    bs.length = hs.length ∧
    (hs.zipWith attach bs).length = hs.length ∧
    ((hs.zip bs).map fun x => encode (attach x.1 x.2)) =
      (hs.zipWith attach bs).map encode := by
  induction hs generalizing n bs with
  | nil => simp [loadAll] at loaded; subst bs; simp
  | cons h hs ih =>
    cases hr : read n h with
    | none => simp [loadAll,hr] at loaded
    | some b =>
      cases ht : loadAll read (n+1) hs with
      | none => simp [loadAll,hr,ht] at loaded
      | some tail =>
        simp [loadAll,hr,ht] at loaded
        subst bs
        obtain ⟨a,c,_⟩ := ih tail (n+1) ht
        simp [List.zip,a,c]

theorem loadedPlan (r : Raw) (base old new : Buf) (h : Header) (hs : List Header) (bs : List Buffer)
    (read : Nat → Header → Option Buffer)
    (loaded : loadAll read 0 (h::hs) = some (base::bs))
    (head : Word) (ordered : h.origin.val ≤ head.val)
    (run : replica.replay_edits source (adapter allow)
      ((hs.zip bs).map fun x => encode (attach x.1 x.2)) base h.origin head = ok (true,old))
    (diff five : Bool) (shape : (h::hs).length ≤ if diff then 2 else 33)
    (prev : Option (N × N)) (pending : Option Layout) (n : Nat)
    (total : Word)
    (sum : let ps := hs.zipWith attach bs; folding.sum source ((retained base ps).map (fun x => cap x.val.length)) =
      ok (some total)) :
    let ps := hs.zipWith attach bs
    let raw := {r with history := total, depth := cap (ps.length+1)}
    let active : Layout := if diff then .differential else .log
    let image := if diff then base.val else []
    let obs := input raw old.val new.val image (chunks old.val new.val) five prev
    let c : Control := ⟨active,pending⟩
    old.val = ps.foldl splice base.val ∧
    (∀ p ∈ ps, h.origin.val < p.origin.val ∧ p.origin.val ≤ head.val) ∧
    (∀ k, (observed obs k).depth.val = ps.length+1 ∧
      (observed obs k).retained.val = ((retained base ps).map fun x => x.val.length).sum) ∧
    ∃ space, let t := roundMarket active obs space
      ((∀ y, ¬fits t y) ∧ ∀ result, execute active obs pending result = ok (c,false)) ∨
      (∃ q : Forecast, (∀ y, fits t y → Wins t q.winner y) ∧ Readable c q ∧
        ∀ w last, History c q (w,MigrationCTL.Phase.pinned,running) last → ∀ kept : Bool,
        let p := phase w five n
        ∃ bound, History c q (w,p,running) bound ∧
          Above (MigrationCTL.version w (chosen p kept)) bound ∧
          AG engine (w,p,recovered (chosen p kept)) (guarantee engine bound)) := by
  have tail : loadAll read 1 hs = some bs := by
    cases hr : read 0 h <;> cases ht : loadAll read 1 hs <;>
      simp [loadAll,hr,ht] at loaded ⊢
    exact loaded.2
  obtain ⟨_,len,eq⟩ := paired read hs bs 1 tail
  rw [eq] at run
  apply replayPlan allow r base old new _ h.origin head ordered run diff five _ prev pending n total sum
  rw [len]
  cases diff <;> simp at shape ⊢ <;> omega

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaStorage
