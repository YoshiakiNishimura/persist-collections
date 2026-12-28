import HistoryPublish

namespace PersistCollectionsProofKernel.HistoryBusy
open Aeneas Aeneas.Std Result
abbrev K := Std.U64

def retry (n : Nat) := min 30000 (max n (min 2000 (2 * max 250 n)))

theorem doubled (ms : K) (small : ms.val ≤ 2000) :
    ∃ z, history_gc.backoff ms 2000#u64 = ok z ∧ z.val = min 2000 (2*ms.val) := by
  have eq : (core.num.U64.saturating_add ms ms).val = ms.val + ms.val := by
    simp only [core.num.U64.saturating_add,UScalar.saturating_add,UScalar.val,BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by scalar_tac)]
    rw [UScalar.max_UScalarTy_U64_eq,U64.max_eq]
    change min 18446744073709551615 (ms.val + ms.val) = _
    exact min_eq_right (by omega)
  simp only [history_gc.backoff,lift,bind_ok]
  split
  next h =>
    change 2000 < (core.num.U64.saturating_add ms ms).val at h
    exact ⟨_,rfl,show 2000 = _ by omega⟩
  next h =>
    change ¬ 2000 < (core.num.U64.saturating_add ms ms).val at h
    exact ⟨_,rfl,by omega⟩

theorem busy (ms : K) :
    ∃ z, history_gc.busy_delay ms = ok z ∧ z.val = retry ms.val := by
  have a : ms ≥ 30000#u64 ↔ ms.val ≥ 30000 := Iff.rfl
  have b : ms ≥ 2000#u64 ↔ ms.val ≥ 2000 := Iff.rfl
  have c : ms < 250#u64 ↔ ms.val < 250 := Iff.rfl
  simp only [history_gc.busy_delay,a,b,c,retry]
  split
  · exact ⟨_,rfl,show 30000 = _ by omega⟩
  split
  · exact ⟨_,rfl,by omega⟩
  split
  · obtain ⟨z,h,v⟩ := doubled 250#u64 (by decide)
    change z.val = min 2000 (2*250) at v
    exact ⟨z,by rw [bind_ok,h],by omega⟩
  · obtain ⟨z,h,v⟩ := doubled ms (by omega)
    exact ⟨z,by rw [bind_ok,h],by omega⟩

theorem stable (n : Nat) : retry (retry (retry n)) = min 30000 (max 2000 n) := by
  unfold retry
  omega

theorem fixed (n : Nat) :
    retry (min 30000 (max 2000 n)) = min 30000 (max 2000 n) := by
  unfold retry; omega

-- T represents all unchanged controller fields: active and pending
-- strategies, switches, costs, budget and previous file count.
variable {T E : Type}
abbrev Timer (T : Type) := T × K

def contend (s : Timer T) : Result (Timer T) := do
  let ms ← history_gc.busy_delay s.2
  let pair ← history_gc.publish (E := Unit) s (.Ok (s.1,ms))
  ok pair.2

def repeatBusy (s : Timer T) : Nat → Result (Timer T)
  | 0 => ok s
  | n+1 => do
    let t ← repeatBusy s n
    contend t

theorem one (s : Timer T) :
    ∃ z, contend s = ok (s.1,z) ∧ z.val = retry s.2.val := by
  obtain ⟨z,call,value⟩ := busy s.2
  exact ⟨z,by simp only [contend,call,history_gc.publish,bind_ok],value⟩

theorem bounded (s : Timer T) (n : Nat)
    (hi : s.2.val ≤ 30000) :
    ∃ z, repeatBusy s n = ok (s.1,z) ∧ s.2.val ≤ z.val ∧ z.val ≤ 30000 := by
  induction n with
  | zero => exact ⟨s.2,rfl,le_rfl,hi⟩
  | succ n ih =>
    obtain ⟨z,h,l,u⟩ := ih
    obtain ⟨v,e,val⟩ := one (s.1,z)
    change v.val = retry z.val at val
    unfold retry at val
    exact ⟨v,by rw [repeatBusy,h,bind_ok]; exact e,by omega,by omega⟩

theorem settled (s : Timer T) (n : Nat) :
    ∃ z, repeatBusy s (n+3) = ok (s.1,z) ∧ z.val = min 30000 (max 2000 s.2.val) := by
  induction n with
  | zero =>
    obtain ⟨a,ha,va⟩ := one s
    obtain ⟨b,hb,vb⟩ := one (s.1,a)
    obtain ⟨c,hc,vc⟩ := one (s.1,b)
    refine ⟨c,?_,?_⟩
    · simp only [repeatBusy,bind_ok,ha,hb,hc]
    · change c.val = retry b.val at vc
      change b.val = retry a.val at vb
      rw [vc,vb,va,stable]
  | succ n ih =>
    obtain ⟨z,h,v⟩ := ih
    obtain ⟨a,ha,va⟩ := one (s.1,z)
    change a.val = retry z.val at va
    exact ⟨a,by rw [repeatBusy,h,bind_ok]; exact ha,by rw [va,v,fixed]⟩

open HistoryPublish (Input specified updateControl applyTicks)
open ControllerStep (State)
open Maintenance.Allocator.Mutation.Recursive.HistoryGc (delay_bounds directory_choice directory_spec)

-- Control and delay projection. elapsed is clipped nanoseconds; growth
-- is computed against the previous successful file-count baseline.
inductive Event (E : Type) where
  | failure (err : E)
  | busy
  | complete (input : Input) (removed elapsed eligible bytes growth : K)

abbrev Scheduled := Timer (State K)

def advance (s : Scheduled) : Event E → Result Scheduled
  | .failure err => do
    let r ← history_gc.publish s (.Err err)
    ok r.2
  | .busy => contend s
  | .complete i removed elapsed eligible bytes growth => do
    let ctl ← updateControl s.1 i
    let delay ← history_gc.delay s.2 removed elapsed eligible bytes growth
    let r ← history_gc.publish (E := Unit) s (.Ok (ctl,delay))
    ok r.2

def inputs (events : List (Event E)) :=
  events.filterMap fun ev => match ev with
    | .complete i _ _ _ _ _ => some i
    | _ => none

def Valid (ms : K) := 250 ≤ ms.val ∧ ms.val ≤ 30000

theorem mixed (s : Scheduled) (valid : Valid s.2) (events : List (Event E)) :
    ∃ out, applyTicks advance s events = ok out ∧ Valid out.2 ∧
      applyTicks specified s.1 (inputs events) = ok out.1 := by
  induction events generalizing s with
  | nil => exact ⟨s,rfl,valid,rfl⟩
  | cons e rest ih =>
    cases e with
    | failure err =>
      simp only [applyTicks,advance,HistoryPublish.error,bind_ok]
      exact ih s valid
    | busy =>
      obtain ⟨z,call,val⟩ := one s
      have vz : Valid z := by unfold Valid; rw [val]; unfold retry; omega
      simp only [applyTicks,advance,call,bind_ok]
      exact ih (s.1,z) vz
    | complete i removed elapsed eligible bytes growth =>
      obtain ⟨out,call,_⟩ := directory_choice i.window i.files s.1 i.measurement i.budget
      have ctl : updateControl s.1 i = ok out.1 := by
        simp only [updateControl,call,bind_ok]
      have spec : specified s.1 i = ok out.1 := by
        rw [directory_spec] at call
        simp only [specified,call,bind_ok]
      obtain ⟨z,delay,vz⟩ := delay_bounds s.2 removed elapsed eligible bytes growth valid.1
      obtain ⟨last,run,okDelay,control⟩ := ih (out.1,z) vz
      refine ⟨last,?_,okDelay,?_⟩
      · simp only [applyTicks,advance,ctl,delay,HistoryPublish.commit,bind_ok]
        exact run
      · change applyTicks specified s.1 (i :: inputs rest) = _
        rw [applyTicks,spec,bind_ok]
        exact control

end PersistCollectionsProofKernel.HistoryBusy
