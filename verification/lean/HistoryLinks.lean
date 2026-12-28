import HistorySweep

namespace PersistCollectionsProofKernel.HistoryLinks
open Aeneas Aeneas.Std Result
open PersistCollections.BPlusTree.Cow.Sessions (Values)
open PersistCollections.BPlusTree.Cow.Sessions.MVCC
open PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection
abbrev K := Std.U64

structure Node where
  generation : K
  arena : Std.U32
  address : K

def guard (stop : K) (x y : Node) :=
  history_gc.link_valid x.generation stop y.generation y.arena x.arena y.address x.address

def ValidLink (stop : K) (x y : Node) : Prop :=
  y.arena.val ≤ 1 ∧ stop.val ≤ y.generation.val ∧
  y.generation.val < x.generation.val ∧
  (if y.arena = x.arena then
     x.generation.val = y.generation.val + 1 ∧ y.address.val < x.address.val
   else x.generation.val ≤ y.generation.val + 2)

instance (stop : K) (x y : Node) : Decidable (ValidLink stop x y) := by
  unfold ValidLink; infer_instance

theorem guard_spec (stop : K) (x y : Node) :
    guard stop x y = ok (decide (ValidLink stop x y)) := by
  have bad : y.arena > 1#u32 ↔ y.arena.val > 1 := Iff.rfl
  have low : y.generation < stop ↔ y.generation.val < stop.val := Iff.rfl
  have high : y.generation ≥ x.generation ↔ y.generation.val ≥ x.generation.val := Iff.rfl
  simp only [guard,history_gc.link_valid,bad,low,high,ValidLink]
  split
  · simp; omega
  split
  · simp; omega
  split
  · simp; omega
  next h =>
    have sub := UScalar.sub_spec (x := x.generation) (y := y.generation) (by omega)
    cases e : x.generation - y.generation with
    | ret z =>
      rw [e] at sub
      simp at sub
      have one : z = 1#u64 ↔ z.val = 1 := ⟨fun h => by rw [h];rfl, fun h => UScalar.eq_of_val_eq h⟩
      have two : z ≤ 2#u64 ↔ z.val ≤ 2 := Iff.rfl
      have addr : y.address < x.address ↔ y.address.val < x.address.val := Iff.rfl
      simp only [bind_ok,one,two,addr]
      split_ifs <;> simp only [ok.injEq] <;> apply Bool.eq_iff_iff.mpr <;> simp only [decide_eq_true_eq,Bool.false_eq_true] <;> try omega
      rename_i ne
      exact iff_of_false id (fun r => ne (by rw [sub.1,r.2.2.2.1]; simp))
    | _ => rw [e] at sub; simp at sub

theorem descent {stop : K} {x y : Node} (okLink : guard stop x y = ok true) :
    stop.val ≤ y.generation.val ∧ y.generation.val < x.generation.val ∧
    y.generation.val - stop.val < x.generation.val - stop.val := by
  rw [guard_spec] at okLink
  simp [ValidLink] at okLink
  omega

-- Each call models one completed footer read and visitor. A blocked OS call
-- is outside this total function. Missing input rejects the walk.
def walk (read : Node → Option Node) (stop : K) (x : Node) : Option (Node × List Nat) :=
  if x.generation.val < stop.val then none
  else if x.generation.val = stop.val then some (x,[])
  else match read x with
    | none => none
    | some y =>
      if _h : ValidLink stop x y then
        (walk read stop y).map fun (last,gs) => (last,y.generation.val::gs)
      else none
termination_by x.generation.val - stop.val
decreasing_by
  have le := _h.2.1
  have lt := _h.2.2.1
  omega

theorem walk_spec (read : Node → Option Node) (stop : K) (x last : Node) (gs : List Nat)
    (done : walk read stop x = some (last,gs)) :
    last.generation = stop ∧ gs.Pairwise (· > ·) ∧
    (∀ g ∈ gs, stop.val ≤ g ∧ g < x.generation.val) ∧
    gs.length ≤ x.generation.val - stop.val := by
  rw [walk] at done
  split at done
  · contradiction
  split at done
  next eq =>
    simp at done
    obtain ⟨rfl,rfl⟩ := done
    exact ⟨UScalar.eq_of_val_eq eq,by simp⟩
  split at done
  · contradiction
  next y hy =>
    split at done
    next h =>
      cases e : walk read stop y with
      | none => simp [e] at done
      | some pair =>
        obtain ⟨z,tail⟩ := pair
        simp [e] at done
        obtain ⟨rfl,rfl⟩ := done
        obtain ⟨endEq,sorted,inside,budget⟩ := walk_spec read stop y z tail e
        have le := h.2.1
        have lt := h.2.2.1
        refine ⟨endEq,List.pairwise_cons.mpr ⟨fun g hg => (inside g hg).2,sorted⟩,?_,?_⟩
        · intro g hg
          rcases List.mem_cons.mp hg with rfl|ht
          · exact ⟨le,lt⟩
          · exact ⟨(inside g ht).1,Nat.lt_trans (inside g ht).2 lt⟩
        · rw [List.length_cons]; omega
    · contradiction
termination_by x.generation.val - stop.val
decreasing_by
  simp_all [ValidLink]; omega

-- Discharge the sorted-chain hypothesis of the successful-prefix theorem.
theorem traced_equivalent {ctx : HistorySweep.Context} {c final : HistorySweep.Counts}
    {events} (run : HistorySweep.Prefix ctx c events final)
    (pins chain : List Nat) (read : Node → Option Node) (stop : K) (x last : Node)
    (done : walk read stop x = some (last,chain))
    (bound : ctx.live = protect .markSweep ctx.current.val pins chain)
    (b : Nat) (live : b ∈ pins) (log : List Segment)
    (complete : ∀ z ∈ log, b ≤ z.base → z.base ∈ chain)
    (s : Values) (t : Trace) (q : Query t) :
    HistoryValid s (((needed b (HistorySweep.remaining events log)).filter
      (intersects q)).map Segment.rows) t ↔
      Valid s (current s ((needed b log).map Segment.rows)) t :=
  HistorySweep.prefix_equivalent run .markSweep pins chain bound b live
    (walk_spec read stop x last chain done).2.1 log complete s t q

end PersistCollectionsProofKernel.HistoryLinks
