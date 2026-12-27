import ReplicaOrdered
namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage
open Adaptive.TypedGraph
open ReplicationUnits (Edit Data literal header)
open Planner.Folding (source)
open scoped Classical
noncomputable section
open ReplicaAdapter ReplicaPipeline ReplicaName ReplicaNamespace

structure PartPaths (live : Nat → Prop) where
  name : Nat → Nat → Nat
  old : Nat → Nat → Nat
  fresh : Nat → Nat → Nat
  injective : ∀ i j k l, name i j = name k l → i = k ∧ j = l
  exclusive : ∀ i j, ¬ live (fresh i j)

variable {live : Nat → Prop}

def PartPaths.plan (a : PartPaths live) (d : Storage) (n : Nat) (f : Buffer) : SlotPlan :=
  ⟨a.name n,a.old n,a.fresh n,d.attempts n,f⟩

def Vacant (a : PartPaths live) (s : Staging) (n : Nat) :=
  ∀ m, n ≤ m → ∀ j, s.names (a.name m j) = none

theorem outsideSlots {p i n s t code} (run : OrderedSlots p i n s t code)
    (k : Nat) (outside : ∀ j, k ≠ p.path j) : t.names k = s.names k := by
  induction run with
  | done => rfl
  | stop effect _ => exact otherName effect (outside _)
  | more effect _ _ ih => exact ih.trans (otherName effect (outside _))

theorem stageRow {initial s n} (a : PartPaths live) (d : Storage) (frame : Buffer)
    (before : PrivateRun live initial s) (empty : Vacant a s n)
    {code} (exec : replica.emit_slots (unitSink (d.attempts n) frame) () d.five = ok (code,())) :
    ∃ t, OrderedSlots (a.plan d n frame) 0 (width d.five).val s t code ∧
      PrivateRun live initial t ∧ Vacant a t (n+1) := by
  obtain ⟨t,c,run,steps,after⟩ := orderedSlots (a.plan d n frame) d.five
    (fun i j _ _ eq => (a.injective n i n j eq).2) before
    (fun j _ _ => ⟨empty n le_rfl j,a.exclusive n j⟩)
  change replica.emit_slots (unitSink (d.attempts n) frame) () d.five = ok (c,()) at run
  rw [exec,Result.ok.injEq,Prod.mk.injEq] at run
  refine ⟨t,run.1.symm ▸ steps,after,?_⟩
  intro m hm j
  rw [outsideSlots steps _ (fun k eq => by have := (a.injective m j n k eq).1; omega)]
  exact empty m (by omega) j

variable (a : PartPaths live) (d : Storage) (fresh : Word) (p : PriorImage) (os : List Word)

def partFrame (n : Nat) (x : DiskEdit) (hn : n < 2^UScalarTy.Usize.numBits)
    (hx : (toEdit x).body.length ≤ vecLimit) :=
  asFrame (guardedOrigin p os fresh n x) (UScalar.ofNatCore n hn) (toEdit x).body hx

inductive PartSteps : Nat → List DiskEdit → Staging → Staging → Prop where
  | nil {n s} : PartSteps n [] s s
  | cons {n x xs s t u} (hn hx)
      (one : OrderedSlots (a.plan d n (partFrame fresh p os n x hn hx))
        0 (width d.five).val s t (.Ok ()))
      (rest : PartSteps (n+1) xs t u) : PartSteps n (x::xs) s u

theorem stagePrefix {initial s n xs rows} (before : PrivateRun live initial s)
    (empty : Vacant a s n) (completed : PrefixRows d fresh p os n xs rows) :
    ∃ t, PartSteps a d fresh p os n xs s t ∧ PrivateRun live initial t ∧
      Vacant a t (n+xs.length) := by
  induction xs generalizing s n rows with
  | nil => exact ⟨s,.nil,before,empty⟩
  | cons x xs ih =>
    obtain ⟨r,_,one⟩ := completed.2 0 x rfl
    have suffix : PrefixRows d fresh p os (n+1) xs rows.tail := by
      refine ⟨by simp [completed.1],?_⟩
      intro j y eq
      obtain ⟨v,atRow,atIndex⟩ := completed.2 (j+1) y (by simpa)
      refine ⟨v,by simpa using atRow,?_⟩
      rw [show n+1+j = n+(j+1) by omega]
      exact atIndex
    simp only [Nat.add_zero,atEdit,writeRecord] at one
    split at one <;> try contradiction
    split at one <;> try contradiction
    split at one <;> try contradiction
    rename_i hn hx exec
    obtain ⟨t,slots,after,vacant⟩ := stageRow a d _ before empty exec
    obtain ⟨u,rest,final,last⟩ := ih after vacant suffix
    exact ⟨u,.cons hn hx slots rest,final,by simpa [Nat.add_assoc,Nat.add_comm 1] using last⟩

theorem stageFailure (initial : Nat → Item) {xs out}
    (failed : FailedPosition d fresh p os xs out) :
    ∃ pre x post s t, ∃ (i : Size) (hx : (toEdit x).body.length ≤ vecLimit),
      xs = pre ++ x::post ∧ out.length = pre.length ∧ i.val = out.length ∧
      PartSteps a d fresh p os 0 pre (beginStage initial) s ∧
      OrderedSlots (a.plan d out.length
        (asFrame (guardedOrigin p os fresh out.length x) i (toEdit x).body hx))
        0 (width d.five).val s t (.Err ()) ∧
      PrivateRun live initial t ∧ Vacant a t (out.length+1) ∧
      (∀ k, live k → t.bytes k = initial k) ∧
      ∃ j < (width d.five).val,
        acceptedSlot (d.attempts out.length j)
          (asFrame (guardedOrigin p os fresh out.length x) i (toEdit x).body hx) = false ∧
        (∀ k < j, acceptedSlot (d.attempts out.length k)
          (asFrame (guardedOrigin p os fresh out.length x) i (toEdit x).body hx) = true) ∧
        ∀ k, j < k → k < (width d.five).val → t.names (a.name out.length k) = none := by
  obtain ⟨pre,x,post,split,len,completed,i,eq,hx,bad⟩ := failed
  obtain ⟨s,steps,run,vacant⟩ := stagePrefix a d fresh p os
    (PrivateRun.start (initial := initial)) (fun _ _ _ => rfl) completed
  rw [Nat.zero_add,← len] at vacant
  obtain ⟨t,stop,after,last⟩ := stageRow a d _ run vacant ((slotFailure _ _ _).mpr bad)
  obtain ⟨j,_,hi,reject,good,untouched⟩ := firstSlotError stop rfl
    (fun k l _ _ h => (a.injective out.length k out.length l h).2)
  rw [Nat.zero_add] at hi
  refine ⟨pre,x,post,s,t,i,hx,split,len,eq,steps,stop,after,last,
    (privateInvariant after).2,j,hi,reject,fun k hk => good k (by omega) hk,?_⟩
  intro k lo top
  exact (untouched k lo (by omega)).trans (vacant out.length le_rfl k)

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
