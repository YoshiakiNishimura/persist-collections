import SessionReuse

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.PointGet
open Aeneas Aeneas.Std Result

variable {K α : Type} [LinearOrder K] {p b : Nat}
variable {c : Payload α p b} {s : Shape α K} {d : Snapshot α}

-- A second validation uses the very same link and the very same page.
-- A different incoming link must still check the fence on a hit.
def recheck (s : Shape α K) (d : Snapshot α) (c : Payload α p b) (x : Access K) :=
  match c.entries x.link.request.address with
  | some v => ok (validate s.keys x.link.first (some v),c)
  | none => inspectPage s x.parent d c x.link >>= fun step =>
      match validate s.keys x.link.first step.1 with
      | none => ok (none,c)
      | some v => ok (some v,step.2)

theorem onceEq (s : Shape α K) (sound : c.Sound d) (x : Access K) :
    recheck s d c x = fast s d c x := by
  unfold recheck fast
  cases c.entries x.link.request.address with
  | some => rfl
  | none =>
    obtain ⟨value,next,step,_,fail⟩ := inspectState s x.parent sound x.link
    cases value with
    | none => simp [step,fail rfl,validate]
    | some v =>
      have accepted := (inspectSpec s x.parent sound x.link x.address v).mp ⟨next,step⟩
      have same := (validIff s.keys x.link.first (some v) v).mpr ⟨rfl,accepted.2.1⟩
      simp [step,same]

theorem onceTrace (s : Shape α K) (sound : c.Sound d) (xs : List (Access K)) :
    sequenceReads (recheck s d) c xs = sequenceReads (fast s d) c xs := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    rw [sequenceReads,sequenceReads,onceEq s sound]
    cases hit : c.entries x.link.request.address with
    | some v =>
      have step : fast s d c x = ok (validate s.keys x.link.first (some v),c) := by
        simp [fast,hit]
      simp [step,ih sound]
    | none =>
      obtain ⟨value,next,step,valid,_⟩ := inspectState s x.parent sound x.link
      have eq : fast s d c x = ok (value,next) := by simp [fast,hit,step]
      simp [eq,ih valid]

theorem routeTrace (cert : Certified s c) (sound : c.Sound d) (xs : List (Access K)) :
    sequenceReads (recheck s d) c xs =
      sequenceReads (fun pool x => inspectPage s x.parent d pool x.link) c xs :=
  (onceTrace s sound xs).trans (reuseTrace cert d xs)

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.PointGet
