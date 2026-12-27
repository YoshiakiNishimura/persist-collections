import ReplicaPageWriter
namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaAdapter ReplicaVote
open Adaptive.TypedGraph.ReplicationUnits (pages)
noncomputable section

abbrev Callback (S E : Type) := S → Payload → core.result.Result Unit E × S

def pageSink {S E : Type} (step : Callback S E) : replica.PageSink S E where
  emit s page := ok (step s (raw page.val))

def callbacks {S E : Type} (step : Callback S E) (s : S) :
    List Payload → core.result.Result Unit E × S
  | [] => (.Ok (),s)
  | x::xs => match step s x with
    | (.Err e,t) => (.Err e,t)
    | (.Ok _,t) => callbacks step t xs

theorem emitLoop {S E : Type} (step : Callback S E) (s : S) (b : Buf) :
    replica.emit_pages_loop (pageSink step) s b = ok (callbacks step s (pages (raw b.val))) := by
  unfold replica.emit_pages_loop
  rw [loop]
  by_cases empty : b.val.length = 0
  · simp [replica.emit_pages_loop.body,List.length_eq_zero_iff.mp empty,raw,pages,callbacks]
  obtain ⟨x,y,splitRun,hx,hy⟩ := splitPage b
  have cons : pages (raw b.val) = raw x.val :: pages (raw y.val) := by
    rw [hx,hy]
    have ne : raw b.val ≠ [] := by simp [raw]; intro h; simp [h] at empty
    have unfoldPages (xs : Payload) (pos : xs ≠ []) :
        pages xs = xs.take 4096 :: pages (xs.drop 4096) := by
      cases xs with
      | nil => contradiction
      | cons => rw [pages]
    rw [unfoldPages _ ne]
    simp [raw]
  simp only [replica.emit_pages_loop.body,core.slice.Slice.is_empty,Slice.length,empty,
    decide_false,bind_ok,Bool.false_eq_true,ite_false,splitRun,uncurry,pageSink,cons,callbacks]
  cases run : step s (raw x.val) with
  | mk r t =>
    cases r with
    | Err e => simp only [bind_ok]
    | Ok u =>
      simp only [bind_ok]
      simpa only [replica.emit_pages_loop,replica.emit_pages_loop.body,core.slice.Slice.is_empty,Slice.length,bind_ok,uncurry,pageSink] using emitLoop step t y
termination_by b.val.length
decreasing_by rw [hy,List.length_drop]; omega

theorem emitPages {S E : Type} (step : Callback S E) (s : S) (b : Buf) :
    replica.emit_pages (pageSink step) s b = ok (callbacks step s (pages (raw b.val))) :=
  emitLoop step s b

/-- Fail at the first call after the success budget. Record even that call. -/
def traceStep : Callback (Nat × List Payload) Unit :=
  fun (fuel,seen) page =>
    (if fuel = 0 then .Err () else .Ok (),fuel-1,seen ++ [page])

theorem traceSpec (xs : List Payload) (fuel : Nat) (seen : List Payload) :
    callbacks traceStep (fuel,seen) xs =
      (if fuel < xs.length then .Err () else .Ok (),fuel-xs.length,seen ++ xs.take (fuel+1)) := by
  induction xs generalizing fuel seen with
  | nil => simp [callbacks]
  | cons x xs ih =>
    cases fuel with
    | zero => simp [callbacks,traceStep]
    | succ n =>
      simp only [callbacks,traceStep,Nat.succ_ne_zero,↓reduceIte,Nat.succ_sub_one]
      rw [ih]
      simp [List.append_assoc]

theorem emitTrace (b : Buf) (fuel : Nat) :
    let xs := pages (raw b.val)
    replica.emit_pages (pageSink traceStep) (fuel,[]) b = ok
      (if fuel < xs.length then .Err () else .Ok (),fuel-xs.length,xs.take (fuel+1)) := by
  simp [emitPages,traceSpec]

def manifestStep : Callback (List Payload) Unit :=
  fun seen page => (.Ok (),seen ++ [page])

theorem manifestSpec (xs seen : List Payload) :
    callbacks manifestStep seen xs = (.Ok (),seen ++ xs) := by
  induction xs generalizing seen with
  | nil => simp [callbacks]
  | cons x xs ih =>
    simp only [callbacks,manifestStep]
    rw [ih]
    simp


theorem failurePrefix {S E : Type} (step : Callback S E) (xs : List Payload)
    (s t : S) (err : E) (failed : callbacks step s xs = (.Err err,t)) :
    ∃ pre x post u, xs = pre ++ x::post ∧ callbacks step s pre = (.Ok (),u) ∧
      step u x = (.Err err,t) := by
  induction xs generalizing s with
  | nil => simp [callbacks] at failed
  | cons x xs ih =>
    obtain ⟨r,u,eq⟩ : ∃ r u, step s x = (r,u) := ⟨_,_,rfl⟩
    cases r with
    | Err e =>
      simp [callbacks,eq] at failed
      exact ⟨[],x,xs,s,rfl,rfl,by rw [eq,failed.1,failed.2]⟩
    | Ok _ =>
      simp only [callbacks,eq] at failed
      obtain ⟨pre,y,post,v,split,good,bad⟩ := ih u failed
      exact ⟨x::pre,y,post,v,by rw [split]; rfl,by simp [callbacks,eq,good],bad⟩

open ReplicaStorage Adaptive.TypedGraph Adaptive.TypedGraph.AdaptiveReplication
open PersistCollections RepeatedRecoveryCTL RecoveryCTL.Mode
open MigrationCTL (engine)

theorem emittedRead {head five crc} {rs : List Part} (b : Buffer)
    (written : PageWriter head (raw b.val) (rs.map Part.origin))
    (files : Files five crc 0 rs (pageEntries (raw b.val))) :
    ∃ blocks, replica.emit_pages (pageSink manifestStep) [] b = ok (.Ok (),blocks) ∧
      readParts head five crc rs = ok (some blocks) ∧ blocks.flatten = raw b.val ∧
      finalCheck crc b b.len (crc (raw b.val)) = ok true := by
  have eq : (pageEntries (raw b.val)).map ReplicationUnits.Edit.body = pages (raw b.val) := by
    simp [pageEntries,ReplicationUnits.plan,List.map_map,Function.comp_def,ReplicationUnits.literal]
  obtain ⟨_,_,_,run,_⟩ := partGroups (emittedParts (pageEmissions written files))
  rw [eq] at run
  exact ⟨pages (raw b.val),by simp [emitPages,manifestSpec],run,ReplicationUnits.pageJoin _,
    (finalCheckSpec _ _ _ _).mpr ⟨rfl,rfl⟩⟩

def stageResponse {E : Type} (result : core.result.Result Unit E)
    (other : replica.Barrier → Bool) : replica.Barrier → Bool
  | .Stage => match result with
    | .Err _ => false
    | .Ok _ => other .Stage
  | op => other op

theorem emitFailure {S E : Type} (step : Callback S E) (s : S) (b : Buffer)
    (err : E) (t : S) (failed : callbacks step s (pages (raw b.val)) = (.Err err,t))
    (other : replica.Barrier → Bool) (slots : Nat → Bool) (five kept : Bool)
    {c q w last} (h : History c q (w,MigrationCTL.Phase.pinned,running) last) :
    ∃ result, replica.emit_pages (pageSink step) s b = ok (result,t) ∧ result = .Err err ∧
      replica.publish (barriers (stageResponse result other) slots) () five = ok (.Rejected,()) ∧
      Replication.chosen MigrationCTL.Phase.pinned kept = .source ∧
      Above (MigrationCTL.version w .source) last ∧
      AG engine (w,MigrationCTL.Phase.pinned,recovered .source) (guarantee engine last) := by
  refine ⟨.Err err,by rw [emitPages,failed],rfl,?_,rfl,?_⟩
  · simp [replica.publish,barriers,stageResponse]
  · exact restartSafety h kept

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
