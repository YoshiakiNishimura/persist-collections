import HistoryFlag

namespace PersistCollectionsProofKernel.HistoryVisit
open PersistCollections.BPlusTree.Cow.Sessions.MVCC
open HistoryRows (Row project)
open HistoryFlag (Map State clear update validate projected)
open HistoryStream (stream)
open HistoryNet (backward)
open HistorySweep (K)
open HistoryLinks (Node walk)

def insert (m : Map) (r : Row) : Map :=
  fun k => if k = r.key then backward (m k) (some (r.old,r.new)) else m k

theorem key (rs : List Row) (m : Map) (k : Nat) :
    rs.foldl insert m k = (project k rs).foldl backward (m k) := by
  induction rs generalizing m with
  | nil => rfl
  | cons r rs ih =>
    rw [List.foldl_cons,ih]
    by_cases h : k = r.key <;> simp [project,insert,h]

def selected (want : Nat → Bool) (rows : List Row) := rows.filter (fun r => want r.key)

def visit (want : Nat → Bool) (stop : Nat) (s : State) (pair : Nat × List Row) : State :=
  let rs := selected want pair.2
  if pair.1 = stop then rs.foldl update s else (s.1,rs.foldl insert s.2)

def initial : State := (false,fun _ => none)

theorem prior (want : Nat → Bool) (stop : Nat) (ns : List Nat) (newer : List (List Row))
    (len : ns.length = newer.length) (different : stop ∉ ns) :
    (ns.zip newer.reverse).foldl (visit want stop) initial =
      (false,fun k => if want k then stream k newer else none) := by
  induction newer generalizing ns with
  | nil => have e := List.length_eq_zero_iff.mp len; subst ns; simp [initial,stream]
  | cons r rs ih =>
    cases ns using List.reverseRecOn with
    | nil => simp at len
    | append_singleton ns n =>
      simp at len different
      rw [List.reverse_cons,List.zip_append (by simpa using len),List.foldl_append,
        ih ns len different.1]
      simp only [List.zip_cons_cons,List.zip_nil_left,List.foldl_cons,List.foldl_nil,
        visit,ite_eq_right (Ne.symm different.2),Prod.mk.injEq,true_and]
      funext k
      rw [key,selected,projected]
      cases h : want k <;> simp [stream,List.foldl_append]

theorem terminal (get : Node → Option Node) (stop : K) (x last : Node) (ns : List Nat)
    (done : walk get stop x = some (last,ns)) :
    (ns = [] ∧ x.generation = stop) ∨
      ∃ pre, ns = pre ++ [stop.val] ∧ stop.val ∉ pre := by
  rw [walk] at done
  split at done
  · contradiction
  split at done
  next eq =>
    simp at done
    exact .inl ⟨done.2,Aeneas.Std.UScalar.eq_of_val_eq eq⟩
  split at done
  · contradiction
  next y _ =>
    split at done
    next h =>
      cases e : walk get stop y with
      | none => simp [e] at done
      | some pair =>
        obtain ⟨z,tail⟩ := pair
        simp [e] at done
        obtain ⟨rfl,rfl⟩ := done
        right
        rcases terminal get stop y z tail e with ⟨rfl,eq⟩ | ⟨pre,rfl,ne⟩
        · exact ⟨[],by simp [eq]⟩
        · have gt := ((HistoryLinks.walk_spec get stop y z _ e).2.2.1
            stop.val (by simp)).2
          exact ⟨y.generation.val::pre,by simp [ne,Nat.ne_of_lt gt]⟩
    · contradiction
termination_by x.generation.val - stop.val
decreasing_by
  simp_all [HistoryLinks.ValidLink]; omega

def accepted (want : Nat → Bool) (base : Nat) (ns : List Nat) (groups : List (List Row)) :=
  ns.length = groups.length ∧ clear ((ns.zip groups.reverse).foldl (visit want base) initial)

theorem equivalent {get stop x last ns} (done : walk get stop x = some (last,ns))
    (want : Nat → Bool) (groups : List (List Row)) (len : ns.length = groups.length) :
    accepted want stop.val ns groups ↔ validate want groups := by
  rw [accepted,and_iff_right len]
  rcases terminal get stop x last ns done with ⟨rfl,_⟩ | ⟨pre,rfl,ne⟩
  · cases groups with
    | nil => simp [clear,initial,unchanged,validate]
    | cons => simp at len
  · cases groups with
    | nil => simp at len
    | cons r rs =>
      simp at len
      rw [List.reverse_cons,List.zip_append (by simpa using len),List.foldl_append,
        prior want stop.val pre rs len ne]
      simp [visit,selected,validate]


theorem count {c limit files inputs outputs}
    (decoded : HistoryRows.load c limit files = some inputs)
    (ok : List.Forall₂ HistoryStream.Blocks inputs outputs) :
    files.length = outputs.length := by
  unfold HistoryRows.load at decoded
  obtain ⟨ys,read,rfl⟩ := Option.map_eq_some_iff.mp decoded
  have len : files.length = ys.length := by
    clear ok decoded
    induction files generalizing ys with
    | nil => simp at read; simp [read]
    | cons f fs ih =>
      cases h : HistoryRows.readBatch c limit f with
      | none => simp [List.mapM_cons,h] at read
      | some a =>
        cases e : fs.mapM (HistoryRows.readBatch c limit) with
        | none => simp [List.mapM_cons,h,e] at read
        | some rest =>
          simp [List.mapM_cons,h,e] at read
          subst ys
          simp [ih rest e]
  exact len.trans (by simpa using ok.length_eq)

open HistoryStream (Blocks)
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
    ∀ {get x last ns}, walk get g x = some (last,ns) → ns.length = files.length →
    (accepted (fun k => search (plan tr) (extend points t.edits) k k) g.val ns outputs ↔
      Valid s (run s ((bs.filter (fun b => decide (g.val ≤ b.base))).flatMap Batch.edits)) t) := by
  intro get x last ns done paired
  rw [equivalent done _ _ (paired.trans (count decoded ok))]
  exact HistoryFlag.conflict bs path scan ps covered eq held s t tr stored decoded ok

end PersistCollectionsProofKernel.HistoryVisit
