import HistoryPins
import Routing

namespace PersistCollectionsProofKernel.HistoryCounts
open Aeneas Aeneas.Std Result HistoryPins
open Maintenance.Allocator.Mutation.Recursive.Routing
open PersistCollections.BPlusTree.Cow.Sessions.MVCC.Collection

theorem cutAt (xs : List Nat) (g : Nat) (sorted : xs.Pairwise (· ≤ ·))
    (i : Nat) (hi : i < xs.length) :
    xs[i] ≤ g ↔ i < references xs g := by
  induction xs generalizing i with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp sorted
    by_cases h : a ≤ g
    · cases i with
      | zero => simp [references,h]
      | succ i => simpa [references,h] using ih tail i (by simpa using hi)
    · have no : xs.filter (fun b => decide (b ≤ g)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro b hb
        have := first b hb
        simp; omega
      have lower : a ≤ (a::xs)[i] := by
        cases i with
        | zero => simp
        | succ i => exact first _ (List.getElem_mem (by simpa using hi))
      simp [references,h,no]; omega

abbrev roots (p : Slice K) := p.val.map UScalar.val
abbrev ops := history_gc.PinFences.Insts.Persist_collections_proof_kernelFences

theorem probes (p : Slice K) (g : K) (sorted : (roots p).Pairwise (· ≤ ·))
    (n : Index) (hn : n.val = p.val.length + 1) :
    Probe ops ⟨p,g⟩ n (references (roots p) g.val) := by
  intro i pos lt
  obtain ⟨j,sub,hj⟩ := minus i 1#usize pos
  change j.val = i.val - 1 at hj
  have hj' : j.val < p.val.length := by omega
  have cut := cutAt (roots p) g.val sorted j.val (by simpa [roots] using hj')
  simp only [roots,List.getElem_map] at cut
  have eq : (p.val[j.val] ≤ g) ↔ i.val ≤ references (roots p) g.val := by
    change (p.val[j.val]).val ≤ g.val ↔ _
    unfold roots; omega
  simp [
    history_gc.PinFences.Insts.Persist_collections_proof_kernelFences.at_or_before,
    sub,Slice.index_usize,List.getElem?_eq_getElem hj']
  exact eq

theorem counted (p : Slice K) (g : K) (sorted : (roots p).Pairwise (· ≤ ·))
    (room : p.val.length + 1 < 2 ^ UScalarTy.Usize.numBits) :
    ∃ out : Index, history_gc.pin_count p g = ok out ∧
      out.val = references (roots p) g.val ∧ out.val ≤ p.val.length := by
  let cap := Usize.ofNatCore _ room
  have capval : cap.val = p.val.length + 1 := by simp [cap]
  obtain ⟨n,add,hn⟩ := plus p.len 1#usize cap capval.ge
  change n.val = p.val.length + 1 at hn
  have bound : references (roots p) g.val ≤ p.val.length := by
    simpa [roots,references] using (List.length_filter_le (fun b => decide (b ≤ g.val)) (roots p))
  obtain ⟨out,run,val⟩ := search (probes p g sorted n hn) 0#usize n
    (Nat.zero_le _) (by omega) (le_refl _)
  exact ⟨out,by rw [history_gc.pin_count,add,bind_ok,child_index,run],val,by omega⟩

theorem nonzero {p : Slice K} {g : K} {out : Index}
    (sorted : (roots p).Pairwise (· ≤ ·))
    (room : p.val.length + 1 < 2 ^ UScalarTy.Usize.numBits)
    (run : history_gc.pin_count p g = ok out) :
    0 < out.val ↔ ∃ b ∈ roots p, b ≤ g.val := by
  obtain ⟨v,h,val,_⟩ := counted p g sorted room
  rw [run] at h
  have same : out = v := by simpa using h
  rw [same]
  rw [val,references,List.length_pos_iff_exists_mem]
  simp

theorem busy_retained {xs pins o} (scan : Scan xs pins o)
    {p : Slice K} {g b : K} {out : Index}
    (perm : pins.Perm (roots p)) (sorted : (roots p).Pairwise (· ≤ ·))
    (room : p.val.length + 1 < 2 ^ UScalarTy.Usize.numBits)
    (run : history_gc.pin_count p g = ok out)
    (busyPin : (b,false) ∈ xs) (le : b.val ≤ g.val) : 0 < out.val :=
  (nonzero sorted room run).mpr ⟨b.val,perm.mem_iff.mp ((membership scan b).mpr busyPin),le⟩

theorem protection {p : Slice K} {g : K} {out : Index}
    (sorted : (roots p).Pairwise (· ≤ ·))
    (room : p.val.length + 1 < 2 ^ UScalarTy.Usize.numBits)
    (run : history_gc.pin_count p g = ok out) (now : Nat) (chain : List Nat) :
    decide (out.val ≠ 0) = protect .references now (roots p) chain g.val := by
  obtain ⟨v,h,val,_⟩ := counted p g sorted room
  rw [run] at h
  have same : out = v := by simpa using h
  rw [same,val,protect]
  simp [Nat.pos_iff_ne_zero]

open PersistCollections.BPlusTree.Cow.Sessions (Values)
open PersistCollections.BPlusTree.Cow.Sessions.MVCC
open HistorySweep (Context Counts Prefix deleted remaining preserved)

-- Only successful delta unlinks need a corresponding table lookup.
def Lookups (p : Slice K) (ctx : Context) (events : List (Option K × K)) :=
  ∀ n, deleted events n = true → ∃ g out, g.val = n ∧
    history_gc.pin_count p g = ok out ∧ ctx.live n = decide (out.val ≠ 0)

theorem unlinked_zero {p : Slice K} {ctx : Context} {c final : Counts} {events}
    (sorted : (roots p).Pairwise (· ≤ ·))
    (room : p.val.length + 1 < 2 ^ UScalarTy.Usize.numBits)
    (run : Prefix ctx c events final) (table : Lookups p ctx events)
    (n : Nat) (gone : deleted events n = true) : references (roots p) n = 0 := by
  obtain ⟨g,out,rfl,call,live⟩ := table n gone
  rw [protection sorted room call ctx.current.val []] at live
  by_contra nz
  have yes : ctx.live g.val = true := by simp [live,protect,Nat.pos_iff_ne_zero,nz]
  rw [preserved run _ yes] at gone
  contradiction

theorem interrupted {xs pins o} (scan : Scan xs pins o)
    {p : Slice K} {b : K} (busyPin : (b,false) ∈ xs)
    (perm : pins.Perm (roots p)) (sorted : (roots p).Pairwise (· ≤ ·))
    (room : p.val.length + 1 < 2 ^ UScalarTy.Usize.numBits)
    {ctx : Context} {c final : Counts} {events}
    (run : Prefix ctx c events final) (table : Lookups p ctx events)
    (log : List Segment) (s : Values) (t : Trace) (q : Query t) :
    HistoryValid s (((needed b.val (remaining events log)).filter (intersects q)).map Segment.rows) t ↔
      Valid s (current s ((needed b.val log).map Segment.rows)) t := by
  have safe : needed b.val (remaining events log) = needed b.val log := by
    induction log with
    | nil => rfl
    | cons x xs ih =>
      unfold remaining needed at *
      by_cases h : b.val ≤ x.base
      · have keep : deleted events x.base = false := by
          by_contra! gone
          have zero := unlinked_zero sorted room run table x.base (by simpa using gone)
          have mem := perm.mem_iff.mp ((membership scan b).mpr busyPin)
          have pos : 0 < references (roots p) x.base :=
            List.length_pos_of_mem (List.mem_filter.mpr ⟨mem,decide_eq_true h⟩)
          omega
        simp [keep,h,ih]
      · cases e : deleted events x.base <;> simp [h,e,ih]
  rw [safe]
  exact adaptive_iff_scan (.start log : Adaptive b.val log log) s t q

end PersistCollectionsProofKernel.HistoryCounts
