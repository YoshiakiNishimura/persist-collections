import ReplicaVecOutput
namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage
open Adaptive.TypedGraph
open ReplicationUnits (Edit Data literal header)
open Planner.Folding (source)
open scoped Classical
noncomputable section
open Adaptive.TypedGraph.AdaptiveReplication
open PersistCollections RepeatedRecoveryCTL RecoveryCTL.Mode
open MigrationCTL (Side engine)
open Replication (chosen bundle)
open ReplicaName ReplicaNamespace ReplicaAdapter ReplicaPipeline

open ReplicaDecimal
namespace HeldRoot

namespace Reopened
variable {diff : Bool}

namespace ReceiptWire
open Planner (limit bound)

theorem outputBound (allow : CanPush) (fuel : Nat) (bs : Bytes) (acc : SlotsOut) :
    (outcome allow fuel bs acc).2.rev.length ≤ acc.length + fuel := by
  induction fuel generalizing bs acc with
  | zero =>
    cases bs with
    | nil => simp [outcome]
    | cons b bs => simp only [outcome]; split <;> simp
  | succ k ih =>
    cases bs with
    | nil => simp [outcome]
    | cons b bs =>
      have next (tail : Bytes) (slot : Option Word) :
          (outcome allow k tail (slot::acc)).2.rev.length ≤ acc.length + (k+1) := by
        have h := ih tail (slot::acc)
        simp only [List.length_cons] at h
        omega
      simp only [outcome]
      repeat' first | apply next | split | simp

def deliver (r : Bool × State) : Result (Bool × Option SlotsOut) := do
  if fit : r.2.rev.length ≤ Usize.max then
    let v : Output := alloc.vec.Vec.from r.2.rev.reverse (by simpa using fit)
    let delivered ← replica.receipt_output r.1 v
    ok (r.2.failed, delivered.map (fun out => out.val))
  else ok (true,none)

theorem deliverEq (r : Bool × State) (fit : r.2.rev.length ≤ Usize.max) :
    deliver r = ok (r.2.failed,visible r) := by
  cases h : r.1 <;> simp [deliver,fit,replica.receipt_output,h,visible]

theorem bodyDelivery (allow : CanPush) (fuel : Std.Usize) (input : Input) :
    (do
      let r ← replica.receipt_body (vectorCursor allow) ⟨input.val,[],false⟩ fuel
      deliver r) =
    (do
      let r ← replica.receipt_body (sliceCursor allow) ⟨input.val,[],false⟩ fuel
      ok (r.2.failed,visible r)) := by
  rw [vectorLoop]
  have eq : replica.receipt_body (sliceCursor allow) ⟨input.val,[],false⟩ fuel =
      ok (outcome allow fuel.val input.val []) := by
    simp only [replica.receipt_body,sliceLoopEq _ _ _ _ input.property]
    exact executeEq _ fuel.val _ rfl _ input.property _
  rw [eq]
  simp
  refine deliverEq (outcome allow fuel.val input.val []) ?_
  have h := outputBound allow fuel.val input.val []
  simp at h
  exact h.trans (by scalar_tac)

def vectorDecode (allow : CanPush) (fuel : Std.Usize) (input : Input) :
    Result (Bool × Option SlotsOut) := do
  let checked ← replica.receipt_header input
  match checked with
  | none => ok (false,none)
  | some tail =>
    let r ← replica.receipt_body (vectorCursor allow) ⟨tail.val,[],false⟩ fuel
    deliver r

theorem vectorDecodeEq (allow : CanPush) (fuel : Std.Usize) (input : Input) :
    vectorDecode allow fuel input = decodeCursor allow fuel input.val := by
  rw [← sliceDecodeEq,vectorDecode,sliceDecode]
  congr 1
  funext tail
  cases tail with
  | none => rfl
  | some t => exact bodyDelivery allow fuel t

inductive OpenTrace where
  | allocation
  | invalidReceipt
  | scanned (trace : List Gen × Option Data)

def vectorOpen (allow : CanPush) (fuel : Std.Usize) (input : Input) (start : Word)
    (front : List RawPull) (reader : ImageReader) : Result OpenTrace := do
  let (failed,slots) ← vectorDecode allow fuel input
  if failed then ok .allocation else
    match slots with
    | none => ok .invalidReceipt
    | some xs =>
      let window ← checkedReplay (start,start) xs
      match window with
      | none => ok .invalidReceipt
      | some w =>
        let trace ← exactRead w.2 front reader
        ok (.scanned trace)

theorem vectorOpenCTL {s t : Damaged diff} {log} {disk : Input} (run : FileRun s t log disk.val)
    (start : Word) (exactStart : start.val = s.recovered.round.head.val)
    (fuel : Std.Usize) (allow : CanPush) :
    ∃ slots final, encode slots = disk.val ∧
      checkedReplay (start,start) slots = ok (some final) ∧
      AG (machine diff) (point t.recovered) (guarantee (machine diff) (version s.recovered)) ∧
      ∀ front, ((¬ ∃ x ∈ front, pullFault x) → ∃ rest, PartialListing t.recovered front rest) →
      ∀ images other,
      let result := vectorOpen allow fuel disk start front (atHead t.recovered images other)
      (result = ok .allocation ∧ ∃ acc x, allow acc x = false) ∨
      result = ok (if slots.length > fuel.val then .invalidReceipt else
        .scanned (if (¬ ∃ x ∈ front, pullFault x) ∧ observedDir front (roundGen diff t.recovered.round) ∧
          final.2.val = t.recovered.round.head.val then
          ([roundGen diff t.recovered.round],some (raw (log.foldl advanceRead (readState s)).2.val))
        else ([],none))) := by
  obtain ⟨slots,read,_,final,replay,_,_,ctl,opened⟩ := fileCTL run start exactStart
  refine ⟨slots,final,((canonical _ _ _).mp read).1,replay,ctl,?_⟩
  intro front listing images other
  dsimp only
  rw [vectorOpen,vectorDecodeEq]
  rcases cursorLaw allow fuel disk.val disk.property with normal|⟨fail,denied⟩
  · right
    have parsed := boundedRead fuel.val _ _ read id
    simp only [withDecoded,Option.map_id,id_eq] at parsed
    by_cases fits : slots.length ≤ fuel.val
    · rw [ite_eq_left fits] at parsed
      rw [normal,parsed]
      simp [replay,opened front listing images other,Nat.not_lt.mpr fits]
      split <;> simp
    · rw [ite_eq_right fits] at parsed
      simp [normal,parsed,Nat.lt_of_not_ge fits]
  · exact .inl ⟨by simp [fail],denied⟩

theorem vectorSuccess {s t : Damaged diff} {log} {disk : Input} (run : FileRun s t log disk.val)
    (start : Word) (exactStart : start.val = s.recovered.round.head.val)
    (fuel : Std.Usize) (budget : disk.val.length ≤ fuel.val)
    (front : List RawPull) (clean : ¬ ∃ x ∈ front, pullFault x)
    (listed : ∃ rest, PartialListing t.recovered front rest)
    (seen : observedDir front (roundGen diff t.recovered.round))
    (tight : ∀ slots final, encode slots = disk.val →
      checkedReplay (start,start) slots = ok (some final) →
      final.2.val = t.recovered.round.head.val)
    (images : Nat → ReplicaVote.Slots) (other : ImageReader) :
    vectorOpen (fun _ _ => true) fuel disk start front (atHead t.recovered images other) =
      ok (.scanned ([roundGen diff t.recovered.round],
        some (raw (log.foldl advanceRead (readState s)).2.val))) := by
  obtain ⟨slots,final,bytes,replay,_,all⟩ :=
    vectorOpenCTL run start exactStart fuel (fun _ _ => true)
  have size : slots.length ≤ fuel.val := by
    rw [← bytes] at budget
    have h := enough slots
    simp [encode] at budget
    omega
  rcases all front (fun _ => listed) images other with ⟨_,_,_,bad⟩|answer
  · contradiction
  · rw [ite_eq_right (Nat.not_lt.mpr size),ite_eq_left ⟨clean,seen,tight _ _ bytes replay⟩] at answer
    exact answer

theorem lastAck (xs : List (Option Word)) (g : Word) (w f : Window)
    (h : checkedReplay w (xs ++ [some g]) = ok (some f)) : f = (g,g) := by
  induction xs generalizing w with
  | nil =>
    simp [checkedReplay,replica.receipt_window] at h
    split at h <;> simp_all
  | cons x xs ih =>
    rw [List.cons_append,checkedReplay] at h
    split at h
    · cases eq : replica.receipt_window w x <;> simp [eq] at h
      exact ih _ h
    · simp at h

theorem vectorConfirmed {s t : Damaged diff} {log} {disk : Input} (run : FileRun s t log disk.val)
    (start : Word) (exactStart : start.val = s.recovered.round.head.val)
    (fuel : Std.Usize) (budget : disk.val.length ≤ fuel.val)
    (front : List RawPull) (clean : ¬ ∃ x ∈ front, pullFault x)
    (listed : ∃ rest, PartialListing t.recovered front rest)
    (seen : observedDir front (roundGen diff t.recovered.round))
    (closed : ∃ xs g, codec.decode disk.val = some (xs ++ [some g]))
    (images : Nat → ReplicaVote.Slots) (other : ImageReader) :
    vectorOpen (fun _ _ => true) fuel disk start front (atHead t.recovered images other) =
      ok (.scanned ([roundGen diff t.recovered.round],
        some (raw (log.foldl advanceRead (readState s)).2.val))) := by
  apply vectorSuccess run start exactStart fuel budget front clean listed seen
  intro slots final bytes replay
  obtain ⟨xs,g,h⟩ := closed
  obtain ⟨ys,read,_,f,hr,lo,hi,_⟩ := fileCTL run start exactStart
  have same : codec.decode disk.val = some slots := by
    apply (canonical _ _ _).mpr
    refine ⟨bytes,?_⟩
    rw [← bytes]
    have := enough slots
    simp [encode]
    omega
  rw [h] at same read
  cases Option.some.inj same
  cases Option.some.inj read
  rw [lastAck xs g _ _ replay]
  rw [lastAck xs g _ _ hr] at lo hi
  exact Nat.le_antisymm lo hi

def reservedDecode {E : Type} (reserve : Reservations E) (fuel : Std.Usize) (input : Input) :
    Result (Bool × Option SlotsOut) := do
  let checked ← replica.receipt_header input
  match checked with
  | none => ok (false,none)
  | some tail =>
    let r ← replica.receipt_body (reservedCursor reserve) ⟨tail.val,[],false⟩ fuel
    deliver r

def reservedOpen {E : Type} (reserve : Reservations E) (fuel : Std.Usize) (input : Input) (start : Word)
    (front : List RawPull) (reader : ImageReader) : Result OpenTrace := do
  let (failed,slots) ← reservedDecode reserve fuel input
  if failed then ok .allocation else
    match slots with
    | none => ok .invalidReceipt
    | some xs =>
      let window ← checkedReplay (start,start) xs
      match window with
      | none => ok .invalidReceipt
      | some w =>
        let trace ← exactRead w.2 front reader
        ok (.scanned trace)

def grantedPath (allow : CanPush) : SlotsOut → SlotsOut → Prop
  | _, [] => True
  | acc, x::xs => allow acc x = true ∧ grantedPath allow (x::acc) xs

theorem deniedPrefix (allow : CanPush) (xs : SlotsOut) (fuel : Nat) (acc : SlotsOut)
    (bad : (outcome allow fuel (body xs) acc).2.failed = true) :
    ∃ pre x rest, xs = pre ++ x :: rest ∧ pre.length < fuel ∧
      allow (pre.reverse ++ acc) x = false ∧ grantedPath allow acc pre := by
  induction xs generalizing fuel acc with
  | nil => cases fuel <;> simp [body,outcome] at bad
  | cons x xs ih =>
    cases fuel with
    | zero => cases x <;> simp [body,outcome] at bad
    | succ k =>
      have step : (outcome allow (k+1) (body (x::xs)) acc).2.failed =
          if allow acc x then (outcome allow k (body xs) (x::acc)).2.failed else true := by
        cases x with
        | none => cases h : allow acc none <;> simp [body,outcome,h]
        | some n =>
          have h := digitLength 8 n.val
          have dec : ReplicaCost.cap (number (digitsLE 8 n.val)) = n := by
            apply UScalar.eq_of_val_eq
            rw [numberDigits _ _ (Nat.lt_succ_of_le (bound n))]
            simp [ReplicaCost.cap,min_eq_right (bound n)]
          have take : ∀ ys, (digitsLE 8 n.val ++ ys).take 8 = digitsLE 8 n.val := by intro ys; simpa only [h] using @List.take_left _ (digitsLE 8 n.val) ys
          have drop : ∀ ys, (digitsLE 8 n.val ++ ys).drop 8 = ys := by intro ys; simpa only [h] using @List.drop_left _ (digitsLE 8 n.val) ys
          cases a : allow acc (some n) <;> simp [body,outcome,h,take,drop,dec,a]
      cases a : allow acc x with
      | false => exact ⟨[],x,xs,rfl,by simp,by simpa using a, trivial⟩
      | true =>
        rw [step,ite_eq_left a] at bad
        obtain ⟨pre,y,rest,eq,small,denied,path⟩ := ih k (x::acc) bad
        exact ⟨x::pre,y,rest,by simp [eq],by simpa using small,by simpa using denied,by simp [grantedPath,a,path]⟩

theorem reservedOpenCTL {s t : Damaged diff} {log} {disk : Input} (run : FileRun s t log disk.val)
    (start : Word) (exactStart : start.val = s.recovered.round.head.val)
    (fuel : Std.Usize) {E : Type} (reserve : Reservations E) :
    ∃ slots final, encode slots = disk.val ∧
      checkedReplay (start,start) slots = ok (some final) ∧
      AG (machine diff) (point t.recovered) (guarantee (machine diff) (version s.recovered)) ∧
      ∀ front, ((¬ ∃ x ∈ front, pullFault x) → ∃ rest, PartialListing t.recovered front rest) →
      ∀ images other,
      let result := reservedOpen reserve fuel disk start front (atHead t.recovered images other)
      (result = ok .allocation ∧ ∃ pre x rest e, slots = pre ++ x :: rest ∧
        encode (pre ++ x :: rest) = disk.val ∧
        pre.length < fuel.val ∧ reserve pre.reverse x = .Err e ∧
        grantedPath (permissions reserve) [] pre) ∨
      result = ok (if slots.length > fuel.val then .invalidReceipt else
        .scanned (if (¬ ∃ x ∈ front, pullFault x) ∧ observedDir front (roundGen diff t.recovered.round) ∧
          final.2.val = t.recovered.round.head.val then
          ([roundGen diff t.recovered.round],some (raw (log.foldl advanceRead (readState s)).2.val))
        else ([],none))) := by
  have eq : reservedOpen reserve = vectorOpen (permissions reserve) := by
    unfold reservedOpen reservedDecode vectorOpen vectorDecode
    rw [reservedCursorEq]
  rw [eq]
  obtain ⟨slots,read,_,final,replay,_,_,ctl,opened⟩ := fileCTL run start exactStart
  refine ⟨slots,final,((canonical _ _ _).mp read).1,replay,ctl,?_⟩
  intro front listing images other
  dsimp only
  rw [vectorOpen,vectorDecodeEq]
  rcases cursorLaw (permissions reserve) fuel disk.val disk.property with normal|⟨fail,_⟩
  · right
    have parsed := boundedRead fuel.val _ _ read id
    simp only [withDecoded,Option.map_id,id_eq] at parsed
    by_cases fits : slots.length ≤ fuel.val
    · rw [ite_eq_left fits] at parsed
      rw [normal,parsed]
      simp [replay,opened front listing images other,Nat.not_lt.mpr fits]
      split <;> simp
    · rw [ite_eq_right fits] at parsed
      simp [normal,parsed,Nat.lt_of_not_ge fits]
  · left
    have bytes := ((canonical _ _ _).mp read).1
    have fit : (body slots).length ≤ Usize.max := by
      have size := disk.property
      rw [← bytes] at size
      simp [encode] at size
      omega
    have bodyEq : replica.receipt_body (cursor (permissions reserve))
        ⟨body slots,[],false⟩ fuel =
        ok (outcome (permissions reserve) fuel.val (body slots) []) :=
      executeEq _ _ _ rfl _ fit _
    have denied : (outcome (permissions reserve) fuel.val (body slots) []).2.failed = true := by
      rw [← bytes] at fail
      simp [decodeCursor,encode,bodyEq] at fail
      exact fail.1
    obtain ⟨pre,y,rest,splitAt,small,err,path⟩ :=
      deniedPrefix (permissions reserve) slots fuel.val [] denied
    refine ⟨by simp [fail],pre,y,rest,?_⟩
    simp only [List.append_nil,permissions] at err
    cases h : reserve pre.reverse y with
    | Ok _ => simp [h,granted] at err
    | Err e => exact ⟨e,splitAt,by rw [← splitAt,bytes],small,rfl,path⟩

theorem grantedAt (allow : CanPush) (pre : SlotsOut) (x : Option Word) (rest acc : SlotsOut)
    (path : grantedPath allow acc (pre ++ x::rest)) :
    allow (pre.reverse ++ acc) x = true := by
  induction pre generalizing acc with
  | nil => simpa using (show allow acc x = true from (grantedPath.eq_2 .. ▸ path).1)
  | cons y ys ih =>
    simp only [List.cons_append,grantedPath] at path
    simpa using ih (y::acc) path.2

theorem localDecode {E : Type} (reserve : Reservations E) (fuel : Std.Usize) (disk : Input)
    (xs : SlotsOut) (bytes : encode xs = disk.val)
    (path : grantedPath (permissions reserve) [] xs) :
    reservedDecode reserve fuel disk = vectorDecode (fun _ _ => true) fuel disk := by
  have eq : reservedDecode reserve = vectorDecode (permissions reserve) := by
    unfold reservedDecode vectorDecode
    rw [reservedCursorEq]
  rw [eq,vectorDecodeEq,vectorDecodeEq]
  rcases cursorLaw (fun _ _ => true) fuel disk.val disk.property with good|⟨_,_,_,bad⟩
  · rw [good]
    rcases cursorLaw (permissions reserve) fuel disk.val disk.property with done|⟨fail,_⟩
    · exact done
    have fit : (body xs).length ≤ Usize.max := by
      have size := disk.property
      rw [← bytes] at size
      simp [encode] at size
      omega
    have bodyEq : replica.receipt_body (cursor (permissions reserve))
        ⟨body xs,[],false⟩ fuel =
        ok (outcome (permissions reserve) fuel.val (body xs) []) :=
      executeEq _ _ _ rfl _ fit _
    rw [← bytes] at fail
    simp [decodeCursor,encode,bodyEq] at fail
    obtain ⟨pre,x,rest,splitAt,_,err,_⟩ :=
      deniedPrefix (permissions reserve) xs fuel.val [] fail.1
    rw [splitAt] at path
    rw [grantedAt _ _ _ _ _ path] at err
    contradiction
  · contradiction

theorem reservedConfirmed {s t : Damaged diff} {log} {disk : Input} (run : FileRun s t log disk.val)
    (start : Word) (exactStart : start.val = s.recovered.round.head.val)
    (fuel : Std.Usize) (budget : disk.val.length ≤ fuel.val)
    (front : List RawPull) (clean : ¬ ∃ x ∈ front, pullFault x)
    (listed : ∃ rest, PartialListing t.recovered front rest)
    (seen : observedDir front (roundGen diff t.recovered.round))
    {E : Type} (reserve : Reservations E) (xs : SlotsOut) (g : Word)
    (closed : codec.decode disk.val = some (xs ++ [some g]))
    (path : grantedPath (permissions reserve) [] (xs ++ [some g]))
    (images : Nat → ReplicaVote.Slots) (other : ImageReader) :
    reservedOpen reserve fuel disk start front (atHead t.recovered images other) =
      ok (.scanned ([roundGen diff t.recovered.round],
        some (raw (log.foldl advanceRead (readState s)).2.val))) := by
  have eq := localDecode reserve fuel disk _ ((canonical _ _ _).mp closed).1 path
  unfold reservedOpen
  rw [eq]
  exact vectorConfirmed run start exactStart fuel budget front clean listed seen
    ⟨xs,g,closed⟩ images other

end ReceiptWire
end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
