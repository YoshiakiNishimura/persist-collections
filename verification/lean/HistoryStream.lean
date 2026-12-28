import HistoryRows

namespace PersistCollectionsProofKernel.HistoryStream
open PersistCollections.BPlusTree.Cow.Sessions.MVCC
open HistoryRows (Row project)
open HistoryNet (forward backward)

-- Successful streaming transitions. A decreasing key has no transition.
inductive Emit : Row → List Row → List Row → Prop where
  | finish (p) : Emit p [] [p]
  | repeatKey {p r : Row} {rs out} (eq : r.key = p.key)
      (tail : Emit {p with new := r.new} rs out) : Emit p (r::rs) out
  | flush {p r : Row} {rs out} (lt : p.key < r.key)
      (tail : Emit r rs out) : Emit p (r::rs) (p::out)

theorem lower {p rs out} (h : Emit p rs out) :
    ∀ x ∈ rs, p.key ≤ x.key := by
  induction h with
  | finish => simp
  | repeatKey eq _ ih => simpa [eq] using ih
  | flush lt _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | mem
    · exact lt.le
    · exact lt.le.trans (ih x mem)

theorem absent {k : Nat} {xs : List Row} (h : ∀ x ∈ xs, k < x.key) :
    project k xs = [] := by
  have empty : xs.filter (fun x => decide (k = x.key)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    simp [Nat.ne_of_lt (h x hx)]
  simp [project,empty]

theorem merge (p r : Row) (rs : List Row) (eq : r.key = p.key) (k : Nat) :
    (project k ({p with new := r.new}::rs)).foldl forward none =
    (project k (p::r::rs)).foldl forward none := by
  by_cases h : k = p.key <;> simp [project,h,eq,forward]

theorem equivalent {p rs out} (h : Emit p rs out) (k : Nat) (newer : Delta) :
    (project k out).foldl backward newer =
      backward newer ((project k (p::rs)).foldl forward none) := by
  induction h generalizing newer with
  | finish p =>
    by_cases e : k = p.key <;> simp [project,e,forward,backward]
  | @repeatKey p r rs out eq tail ih => rw [ih newer,merge p r rs eq]
  | @flush p r rs out lt tail ih =>
    by_cases e : k = p.key
    · have empty : project k (r::rs) = [] := by
        apply absent
        intro x hx
        rw [e]
        rcases List.mem_cons.mp hx with rfl | mem
        · exact lt
        · exact Nat.lt_of_lt_of_le lt (lower tail x mem)
      have rest := ih (backward newer (some (p.old,p.new)))
      rw [empty] at rest
      have cons (xs : List Row) : project k (p::xs) = some (p.old,p.new) :: project k xs := by simp [project,e]
      rw [cons,cons,empty,List.foldl_cons]
      exact rest
    · simp [project,e] at ih ⊢
      exact ih newer

inductive Blocks : List Row → List Row → Prop where
  | empty : Blocks [] []
  | more {p rs out rest emitted} (one : Emit p rs out)
      (separate : ∀ a ∈ p::rs, ∀ b ∈ rest, a.key < b.key)
      (tail : Blocks rest emitted) : Blocks ((p::rs) ++ rest) (out ++ emitted)

theorem joined {xs ys} (h : Blocks xs ys) (k : Nat) (newer : Delta) :
    (project k ys).foldl backward newer =
      backward newer ((project k xs).foldl forward none) := by
  have app (a b : List Row) : project k (a ++ b) = project k a ++ project k b := by
    simp [project]
  induction h generalizing newer with
  | empty => rfl
  | @more p rs out rest emitted one sep tail ih =>
    rw [app,app,List.foldl_append,List.foldl_append,ih,equivalent one]
    by_cases hit : ∃ a ∈ p::rs, k = a.key
    · obtain ⟨a,ha,eq⟩ := hit
      rw [absent (k := k) (xs := rest) (by rw [eq]; exact sep a ha)]
      rfl
    · have no : project k (p::rs) = [] := by
        have f : (p::rs).filter (fun x => decide (k = x.key)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro x hx
          simp [show k ≠ x.key from fun eq => hit ⟨x,hx,eq⟩]
        rw [project,f]; rfl
      rw [no]
      rfl

def stream (k : Nat) (groups : List (List Row)) :=
  groups.reverse.foldl (fun acc rows => (project k rows).foldl backward acc) (none : Delta)

theorem generations {inputs outputs} (ok : List.Forall₂ Blocks inputs outputs) (k : Nat) :
    stream k outputs = HistoryNet.net (inputs.map (project k)) := by
  induction ok with
  | nil => rfl
  | cons one _ ih =>
    simp only [stream,HistoryNet.net,List.map_cons,List.reverse_cons,List.foldl_append,
      List.foldl_cons,List.foldl_nil] at *
    rw [joined one,ih]

theorem total (p : Row) (rs : List Row)
    (ordered : (p::rs).Pairwise (fun a b => a.key ≤ b.key)) :
    ∃ out, Emit p rs out := by
  induction rs generalizing p with
  | nil => exact ⟨_,.finish p⟩
  | cons r rs ih =>
    obtain ⟨le,tail⟩ := List.pairwise_cons.mp ordered
    rcases (le r (by simp)).eq_or_lt with eq | lt
    · have sorted : ({p with new := r.new}::rs).Pairwise (fun a b => a.key ≤ b.key) := by
        simpa [List.pairwise_cons,eq] using tail
      obtain ⟨out,ok⟩ := ih _ sorted
      exact ⟨out,.repeatKey eq.symm ok⟩
    · obtain ⟨out,ok⟩ := ih _ tail
      exact ⟨_,.flush lt ok⟩

open PersistCollections.BPlusTree.Cow.Sessions (Values run)
open HistorySweep (K)
open HistoryHolders (Probes Covered live)
open HistoryBuckets (Batch build)
open HistoryBlocks (journal)
open HistoryRequests (Track plan extend)
open HistoryIntervals (search)

theorem conflict {floor retained} (bs : List Batch)
    (path : HistoryRounds.Timeline floor retained (journal (bs.map build)))
    {xs pins o a d now} (scan : HistoryPins.Scan xs pins o) (ps : Probes a xs d)
    (covered : Covered a xs) (eq : floor.val = HistoryPins.oldest o now)
    {g : K} (held : live d g) (s : Values) (t : Trace)
    {ranges points} (tr : Track t.reads ranges points)
    {c limit files} (stored : HistoryRows.Stored t c limit s
      (((needed g.val retained).filter (fun z =>
        search (plan tr) (extend points t.edits) z.lo z.hi)).map Segment.rows).flatten files)
    {inputs outputs} (decoded : HistoryRows.load c limit files = some inputs)
    (ok : List.Forall₂ Blocks inputs outputs) :
    (∀ k, unchanged (if search (plan tr) (extend points t.edits) k k
        then stream k outputs else none)) ↔
      Valid s (run s ((bs.filter (fun b => decide (g.val ≤ b.base))).flatMap Batch.edits)) t := by
  obtain ⟨groups,read,valid⟩ := HistoryRows.conflict bs path scan ps covered eq held s t tr stored
  rw [decoded] at read
  cases read
  simp only [generations ok]
  exact valid

end PersistCollectionsProofKernel.HistoryStream
