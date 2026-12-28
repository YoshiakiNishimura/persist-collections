import HistoryMarked

namespace PersistCollectionsProofKernel.HistoryGaps
open Aeneas Aeneas.Std Result HistoryLinks HistoryCounts

theorem gapSpec (u l : K) (lt : l.val < u.val) :
    ∃ out, history_gc.mark_gap u l = ok out ∧
      out.map UScalar.val = if u.val = l.val + 2 then some (l.val + 1) else none := by
  have sub := UScalar.sub_spec (x := u) (y := l) lt.le
  have h : l < u := lt
  simp only [history_gc.mark_gap,h,ite_true]
  cases e : u - l with
  | ret z =>
    rw [e] at sub
    simp at sub
    have two : z = 2#u64 ↔ u.val = l.val + 2 := by
      constructor
      · intro eq
        have : z.val = 2 := by rw [eq]; rfl
        omega
      · intro eq
        apply UScalar.eq_of_val_eq
        change z.val = 2
        omega
    by_cases skip : u.val = l.val + 2
    · have one := UScalar.sub_spec (x := u) (y := 1#u64) (show 1 ≤ u.val by omega)
      cases f : u - 1#u64 with
      | ret w =>
        rw [f] at one
        simp at one
        exact ⟨some w,by simp [two,skip],by simp [skip]; omega⟩
      | _ => rw [f] at one; simp at one
    · exact ⟨none,by simp [two,skip],by simp [skip]⟩
  | _ => rw [e] at sub; simp at sub

def gaps : Nat → List Nat → List Nat
  | _, [] => []
  | u, l::ls => (if u = l + 2 then [l+1] else []) ++ gaps l ls

theorem coverage (read : Node → Option Node) (stop : K) (x last : Node) (gs : List Nat)
    (done : walk read stop x = some (last,gs)) :
    let holes := gaps x.generation.val gs
    holes.Pairwise (· > ·) ∧
    (∀ g ∈ holes, g < x.generation.val) ∧
    ∀ g, g ∈ gs ↔ stop.val ≤ g ∧ g < x.generation.val ∧ g ∉ holes := by
  rw [walk] at done
  split at done
  · contradiction
  split at done
  next eq =>
    simp at done
    obtain ⟨rfl,rfl⟩ := done
    simp [gaps,eq]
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
        obtain ⟨sorted,below,mem⟩ := coverage read stop y z tail e
        have lo := h.2.1
        have lt := h.2.2.1
        have cap : x.generation.val ≤ y.generation.val + 2 := by
          have := h.2.2.2
          split at this <;> omega
        have outside (g : Nat) (ge : y.generation.val ≤ g) :
            g ∉ gaps y.generation.val tail := fun m => (Nat.not_lt_of_ge ge) (below g m)
        dsimp only
        rw [gaps]
        split
        · simp only [List.singleton_append,List.pairwise_cons,sorted,and_true,List.mem_cons,mem]
          refine ⟨fun g hg => by have := below g hg; omega,?_,?_⟩
          · rintro g (rfl|hg)
            · omega
            · exact Nat.lt_trans (below g hg) lt
          · intro g
            by_cases ge : y.generation.val ≤ g
            · simp [outside g ge]; omega
            · simp [show g ≠ y.generation.val + 1 by omega,show g ≠ y.generation.val by omega]
              omega
        · simp only [List.nil_append,sorted,true_and,List.mem_cons,mem]
          refine ⟨fun g hg => Nat.lt_trans (below g hg) lt,?_⟩
          intro g
          by_cases ge : y.generation.val ≤ g
          · simp [outside g ge]; omega
          · simp [show g ≠ y.generation.val by omega]; omega
    · contradiction
termination_by x.generation.val - stop.val
decreasing_by
  simp_all [ValidLink]; omega

def encode (n : Nat) := 18446744073709551615 - n

theorem keySpec (g : K) :
    ∃ k, history_gc.gap_key g = ok k ∧ k.val = encode g.val := by
  have bound : g.val ≤ 18446744073709551615 := by scalar_tac
  have sub := UScalar.sub_spec (x := core.num.U64.MAX) (y := g) bound
  unfold history_gc.gap_key
  cases e : core.num.U64.MAX - g with
  | ret k =>
    rw [e] at sub
    simp at sub
    exact ⟨k,rfl,sub.1⟩
  | _ => rw [e] at sub; simp at sub

theorem involution (g : K) : encode (encode g.val) = g.val := by
  have bound : g.val ≤ 18446744073709551615 := by scalar_tac
  unfold encode
  omega

theorem compressed {read : Node → Option Node} {stop : K} {x last : Node} {gs : List Nat}
    (done : walk read stop x = some (last,gs)) (p : Slice K) (g : K)
    (packed : roots p = (gaps x.generation.val gs).map encode)
    (room : p.val.length + 1 < 2 ^ UScalarTy.Usize.numBits) :
    history_gc.trace_contains stop x.generation p g = ok (decide (g.val ∈ gs)) := by
  obtain ⟨desc,below,mem⟩ := coverage read stop x last gs done
  have sorted : (roots p).Pairwise (· ≤ ·) := by
    rw [packed,List.pairwise_map]
    exact desc.imp (fun h => Nat.sub_le_sub_left (Nat.le_of_lt h) _)
  obtain ⟨k,key,val⟩ := keySpec g
  have search := HistoryMarked.exactMembership p k sorted room
  have contains : k.val ∈ roots p ↔ g.val ∈ gaps x.generation.val gs := by
    rw [packed,val,List.mem_map]
    constructor
    · rintro ⟨n,inside,eq⟩
      have lt := below n inside
      have cap : x.generation.val ≤ 18446744073709551615 := by scalar_tac
      have bound : g.val ≤ 18446744073709551615 := by scalar_tac
      unfold encode at eq
      have same : n = g.val := by omega
      exact same ▸ inside
    · exact fun h => ⟨_,h,rfl⟩
  have low : stop ≤ g ↔ stop.val ≤ g.val := Iff.rfl
  have high : g < x.generation ↔ g.val < x.generation.val := Iff.rfl
  by_cases a : stop.val ≤ g.val <;> by_cases b : g.val < x.generation.val <;>
    simp [history_gc.trace_contains,low,high,a,b,key,search,contains,mem g]

end PersistCollectionsProofKernel.HistoryGaps
