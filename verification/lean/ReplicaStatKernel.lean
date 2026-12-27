import Generated.Funs
namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result

private theorem sameVal {ty} (a b : UScalar ty) : a = b ↔ a.val = b.val :=
  ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩

theorem identityKernel (d i e j : Std.U64) :
    replica.same_object (d,i) (e,j) = ok (decide ((d.val,i.val) = (e.val,j.val))) := by
  simp [replica.same_object,sameVal]
  split <;> simp_all

theorem stableKernel (a b c d : Std.U32) :
    replica.stable_permissions a b c d = ok (decide (a.val = c.val ∧ b.val = d.val)) := by
  simp [replica.stable_permissions,sameVal]
  split <;> simp_all

theorem permissionsKernel (dev parent : Std.U64) (uid owner mode : Std.U32) :
    replica.stage_permissions dev parent uid owner mode =
      ok (decide (dev.val = parent.val ∧ uid.val = owner.val ∧ mode.val % 512 = 448)) := by
  have rem : ∃ r, mode % 512#u32 = ok r ∧ r.val = mode.val % 512 := by
    change ∃ r, UScalar.rem mode 512#u32 = ok r ∧ _
    simp [UScalar.rem]
    simp only [UScalar.val,BitVec.toNat_umod]
    rfl
  obtain ⟨r,eq,val⟩ := rem
  simp [replica.stage_permissions,sameVal,eq,val]
  split_ifs <;> simp_all

theorem navigationKernel (b : Slice Std.U8) :
    replica.navigation_entry b = ok (decide (b.val = [46#u8] ∨ b.val = [46#u8,46#u8])) := by
  cases eq : b.val with
  | nil => simp [replica.navigation_entry,eq]
  | cons x xs =>
    cases xs with
    | nil => simp [replica.navigation_entry,eq,Slice.index_usize]
    | cons y ys =>
      cases ys with
      | nil =>
        simp [replica.navigation_entry,eq,Slice.index_usize]
        split <;> simp_all
      | cons => simp [replica.navigation_entry,eq]


-- The iterator stops as soon as a non-navigation entry is seen.
def onlyDots : List (Slice Std.U8) → Result Bool
  | [] => ok true
  | b::bs => do
    let dot ← replica.navigation_entry b
    if dot then onlyDots bs else ok false

theorem onlyDotsSpec (xs : List (Slice Std.U8)) :
    onlyDots xs = ok (xs.all (fun b => decide (b.val = [46#u8] ∨ b.val = [46#u8,46#u8]))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [onlyDots,navigationKernel]
    simp only [bind_ok,List.all_cons]
    split <;> simp_all

structure StageSample where
  dev : Std.U64
  ino : Std.U64
  parent : Std.U64
  user : Std.U32
  effective : Std.U32
  mode : Std.U32
  entries : List (Slice Std.U8)
  laterUser : Std.U32
  laterMode : Std.U32
  namedDev : Std.U64
  namedIno : Std.U64

def StageSample.check (s : StageSample) : Result Bool := do
  let first ← replica.stage_permissions s.dev s.parent s.user s.effective s.mode
  if first then
    let empty ← onlyDots s.entries
    if empty then
      let stable ← replica.stable_permissions s.user s.mode s.laterUser s.laterMode
      if stable then replica.same_object (s.dev,s.ino) (s.namedDev,s.namedIno)
      else ok false
    else ok false
  else ok false

theorem stageSampleIff (s : StageSample) :
    s.check = ok true ↔ s.dev.val = s.parent.val ∧ s.user.val = s.effective.val ∧
    s.mode.val % 512 = 448 ∧
    (∀ b ∈ s.entries, b.val = [46#u8] ∨ b.val = [46#u8,46#u8]) ∧
    s.user.val = s.laterUser.val ∧ s.mode.val = s.laterMode.val ∧
    (s.dev.val,s.ino.val) = (s.namedDev.val,s.namedIno.val) := by
  simp [StageSample.check,permissionsKernel,stableKernel,identityKernel,onlyDotsSpec]
  split_ifs <;> simp_all

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
