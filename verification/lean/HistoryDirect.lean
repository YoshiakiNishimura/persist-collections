import HistoryCheckedStream

namespace PersistCollectionsProofKernel.HistoryDirect
open PersistCollections.BPlusTree.Cow.Sessions.MVCC
open HistoryRows (Row project)
open HistoryStream (Emit Blocks stream)
open HistoryNet (backward)

def ordered (x y : Row) := x.key < y.key

theorem run_keys {p rs out} (h : Emit p rs out) :
    out.Pairwise ordered ∧ ∀ x ∈ out, ∃ y ∈ p::rs, x.key = y.key := by
  induction h with
  | finish => simp [ordered]
  | @repeatKey p r rs out eq tail ih =>
    refine ⟨ih.1,?_⟩
    intro x hx
    obtain ⟨y,hy,e⟩ := ih.2 x hx
    rcases List.mem_cons.mp hy with rfl | mem
    · exact ⟨p,by simp,e⟩
    · exact ⟨y,by simp [mem],e⟩
  | @flush p r rs out lt tail ih =>
    constructor
    · refine List.pairwise_cons.mpr ⟨?_,ih.1⟩
      intro x hx
      obtain ⟨y,hy,e⟩ := ih.2 x hx
      unfold ordered
      rw [e]
      rcases List.mem_cons.mp hy with rfl | mem
      · exact lt
      · exact Nat.lt_of_lt_of_le lt (HistoryStream.lower tail y mem)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | mem
      · exact ⟨x,by simp,rfl⟩
      · obtain ⟨y,hy,e⟩ := ih.2 x mem
        exact ⟨y,List.mem_cons_of_mem _ hy,e⟩

theorem unique {xs ys} (h : Blocks xs ys) :
    ys.Pairwise ordered ∧ ∀ x ∈ ys, ∃ y ∈ xs, x.key = y.key := by
  induction h with
  | empty => simp
  | more one sep tail ih =>
    obtain ⟨sorted,origin⟩ := run_keys one
    constructor
    · refine List.pairwise_append.mpr ⟨sorted,ih.1,?_⟩
      intro x hx y hy
      obtain ⟨a,ha,ea⟩ := origin x hx
      obtain ⟨b,hb,eb⟩ := ih.2 y hy
      unfold ordered
      rw [ea,eb]
      exact sep a ha b hb
    · intro x hx
      rcases List.mem_append.mp hx with l | r
      · obtain ⟨y,hy,e⟩ := origin x l
        exact ⟨y,List.mem_append_left _ hy,e⟩
      · obtain ⟨y,hy,e⟩ := ih.2 x r
        exact ⟨y,List.mem_append_right _ hy,e⟩

theorem once {ys} (sorted : List.Pairwise ordered ys) (k : Nat) :
    (project k ys).length ≤ 1 := by
  induction ys with
  | nil => simp [project]
  | cons y ys ih =>
    obtain ⟨sep,tail⟩ := List.pairwise_cons.mp sorted
    by_cases e : k = y.key
    · have empty := HistoryStream.absent (xs := ys) (k := k)
        (fun x hx => by rw [e]; exact sep x hx)
      have eq : project k (y::ys) = some (y.old,y.new) :: project k ys := by simp [project,e]
      simp [eq,empty]
    · simpa [project,e] using ih tail

-- The Boolean marks conflicts for keys absent from the newer map.
def visit (state : Bool × Delta) (row : Delta) : Bool × Delta :=
  match state.2, row with
  | none, some (a,b) => (state.1 || decide (a ≠ b), none)
  | _, _ => (state.1,backward state.2 row)

def accepts (state : Bool × Delta) := state.1 = false ∧ unchanged state.2

theorem single (prior : Delta) (rows : List Delta) (bound : rows.length ≤ 1) :
    accepts (rows.foldl visit (false,prior)) ↔ unchanged (rows.foldl backward prior) := by
  cases rows with
  | nil => simp [accepts]
  | cons r rs =>
    have empty : rs = [] := by simpa using bound
    subst rs
    cases prior <;> cases r <;> simp [visit,accepts,backward,unchanged]

def direct (k : Nat) : List (List Row) → Prop
  | [] => True
  | oldest::newer => accepts ((project k oldest).foldl visit (false,stream k newer))

theorem same {inputs outputs} (ok : List.Forall₂ Blocks inputs outputs) (k : Nat) :
    direct k outputs ↔ unchanged (stream k outputs) := by
  cases ok with
  | nil => exact Iff.rfl
  | cons one rest =>
    rw [direct,single _ _ (once (unique one).1 k)]
    simp [stream,List.foldl_append]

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
    (∀ k, search (plan tr) (extend points t.edits) k k = true → direct k outputs) ↔
      Valid s (run s ((bs.filter (fun b => decide (g.val ≤ b.base))).flatMap Batch.edits)) t := by
  rw [← HistoryStream.conflict bs path scan ps covered eq held s t tr stored decoded ok]
  apply forall_congr'
  intro k
  cases h : search (plan tr) (extend points t.edits) k k with
  | false => simp [unchanged]
  | true => simp [same ok]

end PersistCollectionsProofKernel.HistoryDirect
