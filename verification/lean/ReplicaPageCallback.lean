import ReplicaEmitPages

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage ReplicaName ReplicaNamespace
open scoped Classical
noncomputable section
open ByteWrite (Events)
open ReplicaAdapter ReplicaPipeline
open Adaptive.TypedGraph
open ReplicationUnits (Data Edit Votes)
open ReplicationUnits (literal header)

abbrev WritePage := Nat → Word → Payload → Option Part

def choiceAt (head : Word) (old : List Edit) (os : List Word) (i : Nat) (b : Payload) :=
  match old[i]?, os[i]? with
  | some e, some o => if e = literal b then o else head
  | _, _ => head

def staging (head : Word) (old : List Edit) (os : List Word) (write : WritePage) :
    Callback (List Part) Unit :=
  fun seen b =>
    match write seen.length (choiceAt head old os seen.length b) b with
    | none => (.Err (),seen)
    | some r => (.Ok (),seen ++ [r])

def SlotContract (five : Bool) (crc : Checksum) (write : WritePage) :=
  ∀ n o x r, write n o x = some r →
    ∃ (i : Size) (b : Buffer) (slots : Slots) (as : List FileAttempt) (k : Nat)
      (limit : b.val.length ≤ vecLimit),
      i.val = n ∧ raw b.val = x ∧ r = record o i b crc slots ∧
      as.length = (width five).val ∧
      Emitted (buildFrame o i b limit) as slots.val k ∧ 2*k < as.length

theorem choiceCons (head : Word) (old : List Edit) (os : List Word) (n : Nat)
    (x : Data) (xs : List Data) (sizes : old.length = os.length) :
    origins head (old.drop n) (os.drop n) ((x::xs).map literal) =
      choiceAt head old os n x :: origins head (old.drop (n+1)) (os.drop (n+1)) (xs.map literal) := by
  unfold choiceAt
  rw [← List.head?_drop,← List.head?_drop,← List.drop_drop,← List.drop_drop]
  have eq : (old.drop n).length = (os.drop n).length := by simp [sizes]
  generalize old.drop n = prev at eq ⊢
  generalize os.drop n = slots at eq ⊢
  cases prev <;> cases slots <;> simp [origins] at eq ⊢

theorem stageFiles {five crc write} (contract : SlotContract five crc write)
    (head : Word) (old : List Edit) (os : List Word) (sizes : old.length = os.length)
    (xs : List Data) (seen out : List Part)
    (run : callbacks (staging head old os write) seen xs = (.Ok (),out)) :
    ∃ rs, out = seen ++ rs ∧ Files five crc seen.length rs (xs.map literal) ∧
      rs.map Part.origin = origins head (old.drop seen.length) (os.drop seen.length) (xs.map literal) := by
  induction xs generalizing seen with
  | nil =>
    simp [callbacks] at run
    exact ⟨[],by simp [run],.nil,rfl⟩
  | cons x xs ih =>
    let o := choiceAt head old os seen.length x
    cases h : write seen.length o x with
    | none => unfold o at h; simp [callbacks,staging,h] at run
    | some r =>
      have step : staging head old os write seen x = (.Ok (),seen ++ [r]) := by
        unfold staging
        unfold o at h
        rw [h]
      rw [callbacks,step] at run
      obtain ⟨rs,eq,files,orig⟩ := ih (seen ++ [r]) run
      obtain ⟨i,b,slots,as,k,limit,pos,body,row,config,trace,budget⟩ := contract _ _ _ _ h
      refine ⟨r::rs,by simp [eq],?_,?_⟩
      · simp only [List.length_append,List.length_cons,List.length_nil,zero_add,← pos] at files
        rw [row,← pos,List.map_cons,← body]
        exact .cons o i b 0 0 slots limit config trace budget files
      · rw [choiceCons _ _ _ _ _ _ sizes,List.map_cons,orig]
        simp only [List.length_append,List.length_cons,List.length_nil,zero_add,row,record,o]

inductive Previous (head : Word) : List Edit → List Word → Prop where
  | fresh (positive : 0 < head.val) : Previous head [] []
  | reuse {n bytes os} (prior : PageWriter n bytes os) (inc : n.val < head.val) :
      Previous head (pageEntries bytes) os

theorem stagedPages {head old os five crc write} (prev : Previous head old os)
    (contract : SlotContract five crc write) (b : Buf) (rs : List Part)
    (success : replica.emit_pages (pageSink (staging head old os write)) [] b = ok (.Ok (),rs)) :
    PageWriter head (raw b.val) (rs.map Part.origin) ∧
    Files five crc 0 rs (pageEntries (raw b.val)) ∧
    readParts head five crc rs = ok (some (ReplicationUnits.pages (raw b.val))) := by
  have size : old.length = os.length := by
    cases prev with
    | fresh => rfl
    | reuse prior _ => exact (pageRange prior).1.symm
  rw [emitPages,Result.ok.injEq] at success
  obtain ⟨out,eq,files,orig⟩ := stageFiles contract head old os size _ [] rs success
  simp only [List.nil_append] at eq
  subst out
  simp only [List.length_nil,List.drop_zero] at orig
  have written : PageWriter head (raw b.val) (rs.map Part.origin) := by
    rw [orig]
    cases prev with
    | fresh pos => exact .start head pos _
    | reuse prior inc => exact .step prior head inc _
  obtain ⟨blocks,run,read,_⟩ := emittedRead b written files
  simp [emitPages,manifestSpec] at run
  exact ⟨written,files,by rw [run]; exact read⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
