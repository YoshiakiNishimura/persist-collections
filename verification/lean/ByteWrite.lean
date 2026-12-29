import Generated.Funs
import FileSystem

namespace PersistCollectionsProofKernel.ByteWrite
open Aeneas Aeneas.Std Result
open writing (Attempt)

abbrev Bytes := List Std.U8
abbrev Events := List Attempt
abbrev Buffer := Slice Std.U8

/-- Exhausting a finite script represents an I/O failure or interruption
    of the private write. Only reported progress appends bytes. -/
def device : writing.Sink (Events × Bytes) where
  attempt s b := match s.1 with
    | [] => ok (.Error,s)
    | .Written n :: es => ok (.Written n,es,s.2 ++ b.val.take n.val)
    | e :: es => ok (e,es,s.2)

theorem exactWrite (es : Events) (pre : Bytes) (b : Buffer) :
    ∃ success rest out, writing.complete_loop device (es,pre) b = ok (success,rest,out) ∧
      (if success then out = pre ++ b.val else ∃ tail, out ++ tail = pre ++ b.val) := by
  induction es generalizing pre b with
  | nil =>
    unfold writing.complete_loop
    rw [loop]
    by_cases h : b.length = 0 <;> simp [writing.complete_loop.body,core.slice.Slice.is_empty,h,device]; exact List.length_eq_zero_iff.mp h
  | cons e es ih =>
    unfold writing.complete_loop
    rw [loop]
    by_cases h : b.length = 0
    · simp [writing.complete_loop.body,core.slice.Slice.is_empty,h,device]
      exact List.length_eq_zero_iff.mp h
    cases e with
    | Error => simp [writing.complete_loop.body,core.slice.Slice.is_empty,h,device]
    | Interrupted =>
      simpa [writing.complete_loop,writing.complete_loop.body,core.slice.Slice.is_empty,h,device] using ih pre b
    | Written n =>
      by_cases z : n = 0#usize
      · subst n
        simp [writing.complete_loop.body,core.slice.Slice.is_empty,h,device]
      by_cases big : b.val.length < n.val
      · simp [writing.complete_loop.body,core.slice.Slice.is_empty,h,device,z,big,
          List.take_of_length_le big.le]
      have le : n.val ≤ b.length := Nat.le_of_not_lt big
      have step := ih (pre ++ b.val.take n.val) (b.drop n)
      rw [Slice.getElem!_val_drop,List.append_assoc,List.take_append_drop] at step
      simpa [writing.complete_loop,writing.complete_loop.body,core.slice.Slice.is_empty,h,
        device,z,big,core.slice.index.SliceIndexRangeFromUsizeSlice.index,le] using step

/-- Each block runs the extracted loop with the remaining event stream.
    The final flush can still fail after every byte was accepted. -/
def drain (flush : Bool) (es : Events) (pre : Bytes) :
    List Buffer → Result (Bool × Events × Bytes)
  | [] => ok (flush,es,pre)
  | b :: bs => do
    let (success,rest,out) ← writing.complete device (es,pre) b
    if success then drain flush rest out bs else ok (false,rest,out)

def payload (bs : List Buffer) : Bytes := bs.flatMap fun b => b.val

theorem blocks (flush : Bool) (es : Events) (pre : Bytes) (bs : List Buffer) :
    ∃ success rest out, drain flush es pre bs = ok (success,rest,out) ∧
      (if success then flush = true ∧ out = pre ++ payload bs
       else ∃ tail, out ++ tail = pre ++ payload bs) := by
  induction bs generalizing es pre with
  | nil => cases flush <;> simp [drain,payload]
  | cons b bs ih =>
    obtain ⟨ok',rest,out,run,h⟩ := exactWrite es pre b
    cases ok' with
    | false =>
      obtain ⟨tail,eq⟩ := h
      refine ⟨false,rest,out,?_,tail ++ payload bs,?_⟩
      · simp [drain,writing.complete,run]
      · rw [← List.append_assoc,eq]
        simp [payload]
    | true =>
      change out = pre ++ b.val at h
      subst out
      simpa [drain,writing.complete,run,payload] using ih rest (pre ++ b.val)

-- A batch consists of consecutive runs of already framed page records.
-- A large record can form its own run. The output is a prefix of the intended file
-- even if a block stops partway through a record or the final sync fails.
theorem cowPageDrain (flush : Bool) (es : Events) (old : Bytes)
    (groups : List (List Bytes)) (buffers : List Buffer)
    (packed : buffers.map (fun b => b.val) = groups.map List.flatten) :
    ∃ success rest out, drain flush es old buffers = ok (success,rest,out) ∧
      (if success then flush = true ∧ out = old ++ groups.flatten.flatten
       else ∃ tail, out ++ tail = old ++ groups.flatten.flatten) := by
  obtain ⟨success,rest,out,run,h⟩ := blocks flush es old buffers
  have eq : payload buffers = groups.flatten.flatten := by
    rw [payload, List.flatMap_def, packed]
    clear packed
    induction groups with
    | nil => rfl
    | cons g gs ih => simp [List.flatten_append, ih]
  rw [eq] at h
  exact ⟨success,rest,out,run,h⟩

-- A torn group contains complete frames in request order and at most
-- one proper prefix of the next frame.
inductive FramePrefix : List Bytes → Bytes → Prop where
  | empty : FramePrefix [] []
  | fragment (f : Bytes) (fs : List Bytes) (n : Nat) (short : n < f.length) :
      FramePrefix (f::fs) (f.take n)
  | full (f : Bytes) {fs out} (tail : FramePrefix fs out) :
      FramePrefix (f::fs) (f ++ out)

theorem frameCut (fs : List Bytes) (n : Nat) : FramePrefix fs (fs.flatten.take n) := by
  induction fs generalizing n with
  | nil => simp; exact .empty
  | cons f fs ih =>
    rw [List.flatten_cons,List.take_append]
    by_cases short : n < f.length
    · simpa [Nat.sub_eq_zero_of_le short.le] using FramePrefix.fragment f fs n short
    · rw [List.take_of_length_le (by omega)]
      exact .full _ (ih _)

theorem groupWrite (es : Events) (b : Buffer) (fs : List Bytes) (packed : b.val = fs.flatten) :
    ∃ success rest out, writing.complete_loop device (es,[]) b = ok (success,rest,out) ∧
      FramePrefix fs out ∧ (success = true → out = fs.flatten) := by
  obtain ⟨flag,rest,out,run,h⟩ := exactWrite es [] b
  refine ⟨flag,rest,out,run,?_⟩
  cases flag <;> simp [packed] at h ⊢
  · obtain ⟨tail,e⟩ := h
    have cut := frameCut fs out.length
    rw [← e] at cut
    simpa using cut
  · exact ⟨h.symm ▸ (by simpa only [List.take_length] using frameCut fs fs.flatten.length : FramePrefix fs fs.flatten),h⟩

-- The namespace is stable under the store lock. Model file identities
-- by (device, inode), with bytes read from the same store after seeking.
theorem reusedAppend (store : Nat × Nat → Bytes) (named held : Nat × Nat)
    (same : held = named) (pos : Nat) (es : Events) (b : Buffer) :
    ∃ success rest out,
      writing.complete_loop device (es,(store held).take pos) b =
        ok (success,rest,out) ∧
      writing.complete_loop device (es,(store named).take pos) b =
        ok (success,rest,out) ∧
      (if success then out = (store named).take pos ++ b.val
       else ∃ tail, out ++ tail = (store named).take pos ++ b.val) := by
  subst held
  obtain ⟨success,rest,out,run,h⟩ := exactWrite es ((store named).take pos) b
  exact ⟨success,rest,out,run,run,h⟩

-- After the first blocking receive, drain only an available prefix.
-- The untouched suffix remains in queue order, including on writer failure.
theorem boundedDrain {α : Type} (first : α) (ready : List α) (limit : Nat)
    (pos : 0 < limit) :
    let batch := first :: ready.take (limit - 1)
    batch.length ≤ limit ∧ 0 < batch.length ∧
      batch ++ ready.drop (limit - 1) = first :: ready := by
  simp only [List.length_cons,List.length_take,List.cons_append,List.take_append_drop]
  exact ⟨by omega, by omega, True.intro⟩

-- A timeout, disconnect or full group may stop at any bounded prefix.
-- Only FIFO order and capacity are modeled here, not elapsed time.
theorem timedDrain {α : Type} (first : α) (pending : List α) (limit received : Nat)
    (room : received < limit) :
    let batch := first :: pending.take received
    batch.length ≤ limit ∧ 0 < batch.length ∧
      batch ++ pending.drop received = first :: pending := by
  have h := boundedDrain first pending (received + 1) (by omega)
  simp only [Nat.add_sub_cancel] at h
  exact ⟨Nat.le_trans h.1 room, h.2⟩

-- Durations are integer nanoseconds. The timer controls collection only.
def adaptiveWait (cap elapsed previous ready : Nat) : Nat :=
  if previous = 0 then cap else if previous > 1 ∨ ready > 1 then min cap (elapsed / 2) else 0

theorem adaptiveDrain {α : Type} (first : α) (pending : List α)
    (limit received cap elapsed previous ready : Nat) (room : received < limit) :
    let wait := adaptiveWait cap elapsed previous ready
    let batch := first :: pending.take received
    wait ≤ cap ∧ (previous = 0 → wait = cap) ∧
    (0 < previous → 2 * wait ≤ elapsed) ∧
    (previous = 1 → ready ≤ 1 → wait = 0) ∧
    batch.length ≤ limit ∧ 0 < batch.length ∧
    batch ++ pending.drop received = first :: pending := by
  refine ⟨?_, ?_, ?_, ?_, timedDrain first pending limit received room⟩ <;>
    unfold adaptiveWait <;> split_ifs <;> omega

-- Ready requests are never discarded when the learned target shrinks.
-- ready excludes the first request. extra counts successful timed receives.
theorem demandDrain {α : Type} (first : α) (pending : List α)
    (limit previous ready extra : Nat) (room : ready < limit)
    (wait : extra ≤ (if previous > 1 then min previous limit else limit) - (ready + 1)) :
    let batch := first :: pending.take (ready + extra)
    batch.length ≤ limit ∧ 0 < batch.length ∧
      batch ++ pending.drop (ready + extra) = first :: pending := by
  apply timedDrain
  split at wait <;> omega

-- The prompt policy changes only timed collection. Already received
-- requests remain in the batch, even after a singleton submission.
def promptWait (cap elapsed previous ready : Nat) : Nat :=
  if previous = 1 ∨ (previous = 0 ∧ ready = 1) then 0
  else adaptiveWait cap elapsed previous ready

theorem promptDrain {α : Type} (first : α) (pending : List α)
    (limit previous ready extra cap elapsed : Nat) (room : ready < limit)
    (wait : extra ≤ (if previous > 1 then min previous limit else limit) - (ready + 1))
    (zero : promptWait cap elapsed previous (ready + 1) = 0 → extra = 0) :
    let batch := first :: pending.take (ready + extra)
    promptWait cap elapsed previous (ready + 1) ≤ cap ∧
    ((previous = 1 ∨ (previous = 0 ∧ ready = 0)) → extra = 0) ∧
    batch.length ≤ limit ∧ 0 < batch.length ∧
      batch ++ pending.drop (ready + extra) = first :: pending := by
  refine ⟨?_, ?_, demandDrain first pending limit previous ready extra room wait⟩
  · unfold promptWait adaptiveWait
    split_ifs <;> omega
  · intro h
    apply zero
    unfold promptWait
    split <;> omega

-- Experimental burst policy: resume timed collection after a singleton
-- only when at least two requests are already queued.
def burstWait (cap elapsed previous ready : Nat) : Nat :=
  if previous ≤ 1 ∧ ready = 1 then 0 else adaptiveWait cap elapsed previous ready

theorem burstDrain {α : Type} (first : α) (pending : List α)
    (limit previous ready extra cap elapsed : Nat) (room : ready < limit)
    (wait : extra ≤ (if previous > 1 then min previous limit else limit) - (ready + 1)) :
    let delay := burstWait cap elapsed previous (ready + 1)
    let batch := first :: pending.take (ready + extra)
    delay ≤ cap ∧ (previous ≤ 1 → ready = 0 → delay = 0) ∧
    (previous = 1 → 0 < ready → delay = min cap (elapsed / 2)) ∧
    batch.length ≤ limit ∧ 0 < batch.length ∧
      batch ++ pending.drop (ready + extra) = first :: pending := by
  refine ⟨?_, ?_, ?_, demandDrain first pending limit previous ready extra room wait⟩ <;>
    unfold burstWait adaptiveWait <;> split_ifs <;> omega

-- One optional frame per request. None means preflight rejection.
-- Successful local sync is an explicit premise of a durable group.
inductive Replies (synced : Bytes → Prop) : List (Option Bytes) → List Bytes → List (Option Nat) → Nat → Prop where
  | refused (start) : Replies synced [none] [] [none] start
  | durable (start : Nat) (frames : List Bytes) (es rest : Events) (b : Buffer)
      (packed : b.val = frames.flatten) (out : Bytes)
      (run : writing.complete_loop device (es,[]) b = ok (true,rest,out))
      (barrier : synced out) :
      Replies synced (frames.map some) [out] ((List.range' start frames.length).map some) start
  | split {left right lo ro lr rr start}
      (first : Replies synced left lo lr start)
      (second : Replies synced right ro rr (start + (left.filterMap id).length)) :
      Replies synced (left ++ right) (lo ++ ro) (lr ++ rr) start

-- Old preflight retained both endpoints with each text. Zip the
-- checked ID range with just the pending payloads after sync instead.
def staged {α : Type} (first : Nat) : List α → List (Nat × α × Nat)
  | [] => []
  | x :: xs => (first, x, first + 1) :: staged (first + 1) xs

theorem compactOps {α : Type} (xs : List α) (first : Nat) :
    ((List.range' first xs.length).zip xs).map (fun p => (p.1, p.2, p.1 + 1)) =
      staged first xs := by
  induction xs generalizing first with
  | nil => simp [staged]
  | cons x xs ih => simp [staged, List.range'_succ, ih]

theorem orderedReplies {synced requests batches answers start}
    (h : Replies synced requests batches answers start) :
    batches.flatten = (requests.filterMap id).flatten ∧
    answers.filterMap id = List.range' start (requests.filterMap id).length ∧
    answers.map Option.isSome = requests.map Option.isSome := by
  induction h with
  | refused => simp
  | durable start frames es rest b packed out run barrier =>
    obtain ⟨flag,r,o,call,_,done⟩ := groupWrite es b frames packed
    rw [run] at call
    simp at call
    obtain ⟨rfl,rfl,rfl⟩ := call
    simp [done rfl,List.filterMap_map,Function.comp_def]
  | split _ _ a b =>
    simp only [List.flatten_append,List.filterMap_append,List.map_append,List.length_append,
      a.1,b.1,a.2.1,b.2.1,a.2.2,b.2.2]
    simp


theorem allSynced {synced requests batches answers start}
    (h : Replies synced requests batches answers start) :
    ∀ out ∈ batches, synced out := by
  induction h with
  | refused => simp
  | durable _ _ _ _ _ _ _ _ barrier => simpa using barrier
  | split _ _ left right =>
    intro out mem
    exact (List.mem_append.mp mem).elim (left out) (right out)

private theorem sameAnswers (xs ys : List (Option Nat))
    (shape : xs.map Option.isSome = ys.map Option.isSome)
    (values : xs.filterMap id = ys.filterMap id) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at shape
    | cons y ys =>
      cases x <;> cases y <;> simp at shape values ⊢
      · exact ih ys shape values
      · exact ⟨values.1, ih ys shape values.2⟩

-- For the same ordered preflight outcomes, local barrier implementations
-- and group boundaries can differ. Both runs must satisfy Replies.
theorem equivalentGroups {syncA syncB requests leftBatches bs xs ys start}
    (a : Replies syncA requests leftBatches xs start)
    (b : Replies syncB requests bs ys start) :
    leftBatches.flatten = bs.flatten ∧ xs = ys ∧
    (∀ out ∈ leftBatches, syncA out) ∧ (∀ out ∈ bs, syncB out) := by
  obtain ⟨fa, va, sa⟩ := orderedReplies a
  obtain ⟨fb, vb, sb⟩ := orderedReplies b
  exact ⟨fa.trans fb.symm, sameAnswers xs ys (sa.trans sb.symm) (va.trans vb.symm),
    allSynced a, allSynced b⟩

end PersistCollectionsProofKernel.ByteWrite

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.TypedGraph.FileSystemBridge
open Aeneas Aeneas.Std Result PersistCollections
open PersistCollectionsProofKernel.ByteWrite
open PersistCollectionsProofKernel.CrashFS
open RepeatedRecoveryCTL RecoveryCTL.Mode
open MigrationCTL (Window Media)
open MigrationCTL.Phase
open MigrationBridge (E cut)

/-- Actual temporary inode, including a possible torn private write.
    The selector decoder need only recognize a complete encoding. -/
def byteDisk (w : Window) (k : Nat) (out : Bytes) (fragment : Option Bytes)
    (decode : Bytes → Option Bool) : FS Media :=
  let tmp := CrashFS.write out ({} : Data Bytes)
  let inode := if k < 7 then tmp else fsync tmp
  let bytes := afterCrash inode fragment
  { atCut w.src.media w.dst.media k with
    selector := {stable := bytes.bind decode} }

theorem reads (w : Window) (k : Nat) (out : Bytes) (fragment : Option Bytes)
    (decode : Bytes → Option Bool) (loss : Loss Media)
    (valid : 7 ≤ k → decode out = some true) :
    readVersion w (byteDisk w k out fragment decode) loss =
      readVersion w (atCut w.src.media w.dst.media k) loss := by
  by_cases early : k < 7
  · have h : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases loss with
      | mk a b c d i s => cases a <;> rfl
  have eq : (atCut w.src.media w.dst.media k).selector =
      ({live := some true, stable := some true} : Data Bool) := by
    by_cases big : 12 ≤ k
    · unfold atCut
      rw [List.take_of_length_le (by simpa [CrashFS.ops] using big)]
      rfl
    have h : k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl <;> rfl
  simp [readVersion,byteDisk,recover,early,valid (by omega),eq,afterCrash,fsync,CrashFS.write]

/-- WriteTemp starts at cut 5. Only a complete, flushed stream can
    advance to cut 6 and the subsequent publication protocol. -/
theorem byteRecovery {w : Window} (move : w.update = false) {last}
    (start : RepeatedRecoveryCTL.Trace E (w,pinned,running) last)
    (bs : List Buffer) (es : Events) (flush : Bool)
    (decode : Bytes → Option Bool) (codec : decode (payload bs) = some true)
    (fragment : Option Bytes) (loss : Loss Media) (next : Nat)
    (_lo : 6 ≤ next) (hi : next ≤ 12) :
    ∃ success rest out, drain flush es [] bs = ok (success,rest,out) ∧
      (if success then flush = true ∧ out = payload bs else ∃ tail, out ++ tail = payload bs) ∧
      let k := if success then next else 5
      migration.run (migration.Effects.Blanket (probe w.dst.media)) (k,{original := w.src.media}) =
        ok (outcome k,0,atCut w.src.media w.dst.media k) ∧
      AG E (w,cut (index k),running) (guarantee E last) ∧
      ∃ v, readVersion w (byteDisk w k out fragment decode) loss = some v ∧
        v.value.Valid ∧ Above v last ∧
        RepeatedRecoveryCTL.Trace E (w,cut (index k),
          recovered (if chosen k loss.kept then MigrationCTL.Side.target else MigrationCTL.Side.source)) last := by
  obtain ⟨success,rest,out,run,h⟩ := blocks flush es [] bs
  simp only [List.nil_append] at h
  refine ⟨success,rest,out,run,h,?_⟩
  let k := if success then next else 5
  have bound : k ≤ 12 := by unfold k; split <;> omega
  have valid : 7 ≤ k → decode out = some true := by
    cases success <;> simp_all [k]
  obtain ⟨f,driver,ag,v,rd,safe⟩ := rustRecovery move start k bound loss
  have obs := observed w.src.media w.dst.media k bound
  rw [obs] at driver
  simp only [Result.ok.injEq,Prod.mk.injEq,true_and] at driver
  subst f
  exact ⟨obs,ag,v,(reads w k out fragment decode loss valid).trans rd,safe⟩

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.TypedGraph.FileSystemBridge
