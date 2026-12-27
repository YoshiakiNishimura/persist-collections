import ReplicaPlacement
namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
open Aeneas Aeneas.Std Result ReplicaVote ReplicaStorage
open Adaptive.TypedGraph
open ReplicationUnits (Edit Data literal header)
open Planner.Folding (source)
open scoped Classical
noncomputable section
open ReplicaAdapter ReplicaPipeline ReplicaName ReplicaNamespace

def testReuse (prior : Option DiskEdit) (x : DiskEdit) :=
  replica.reuse_edit (prior.map fun p => (p.2.2,p.1,p.2.1)) x.2.2 x.1 x.2.1

theorem reuseSpec (prior : Option DiskEdit) (x : DiskEdit) :
    testReuse prior x = ok (decide (prior.map toEdit = some (toEdit x))) := by
  obtain ⟨l,r,b⟩ := x
  cases prior with
  | none => simp [testReuse,replica.reuse_edit]
  | some p =>
    obtain ⟨u,v,a⟩ := p
    obtain ⟨k,run,eq⟩ := page a.val b.val a.len b.len rfl rfl
    have m : replica.matched pairs ⟨a,b,false⟩ = ok k := (pairMatch _ _ false).trans run
    have left : u.val = l.val ↔ u = l := ⟨UScalar.eq_of_val_eq,by rintro rfl; rfl⟩
    have right : v.val = r.val ↔ v = r := ⟨UScalar.eq_of_val_eq,by rintro rfl; rfl⟩
    by_cases hl : u = l <;> by_cases hr : v = r <;>
      simp [testReuse,replica.reuse_edit,hl,hr,toEdit,left,right,m,eq,rawInj]

def probe (p : PriorImage) (n : Nat) (x : DiskEdit) :=
  testReuse ((p.blocks[n]?).bind fun b => p.headers[n]?.map fun h => (h.1,h.2,b)) x

theorem probeSpec (p : PriorImage) (n : Nat) (x : DiskEdit) :
    probe p n x = ok (decide ((retained p)[n]? = some (toEdit x))) := by
  rw [probe,reuseSpec,retained,List.getElem?_map,zipped,List.getElem?_zipWith]
  cases p.headers[n]? <;> cases p.blocks[n]? <;> rfl

def guardedOrigin (p : PriorImage) (os : List Word) (fresh : Word) (n : Nat) (x : DiskEdit) :=
  if probe p n x = ok true then os[n]?.getD fresh else fresh

theorem guardOriginSpec (p : PriorImage) (os : List Word) (fresh : Word) (n : Nat) (x : DiskEdit) :
    guardedOrigin p os fresh n x = chooseOrigin fresh (retained p) os n (toEdit x) := by
  rw [guardedOrigin,probeSpec,chooseOrigin]
  cases (retained p)[n]? <;> cases os[n]? <;>
    simp [sameEdit,Result.ok.injEq]

def guardedStep (d : Storage) (fresh : Word) (p : PriorImage) (os : List Word) :
    EditStep Buffer (List Part) Unit :=
  fun seen x =>
    match writeRecord d seen.length (guardedOrigin p os fresh seen.length x) (toEdit x).body with
    | none => (.Err (),seen)
    | some r => (.Ok (),seen ++ [r])

theorem guardedStepSpec (d : Storage) (fresh : Word) (p : PriorImage) (os : List Word) :
    guardedStep d fresh p os = positional d fresh (retained p) os := by
  funext seen x
  simp only [guardedStep,guardOriginSpec,positional]
  split <;> split <;> simp_all

def GuardedFiles (fs : Inodes) (d : Storage) (base paths : Paths) (p : PriorImage) :
    Nat → List Word → List DiskEdit → Prop
  | _, [], [] => True
  | n, o::os, x::xs =>
    (∃ (first : Nat) (i : Size) (_ : i.val = n) (hx : (toEdit x).body.length ≤ vecLimit),
      let frame := asFrame o i (toEdit x).body hx
      (∀ j, j < (width d.five).val → base n j < first) ∧
      (∀ j, j < (width d.five).val → (d.attempts n j).linked = true →
        probe p n x = ok true) ∧
      rawEffects fs d.five (base n) first (d.attempts n) frame ∧
      paths n = pickId (base n) (fun j => first+j) (d.attempts n) frame ∧
      (d.observed n).val = ((List.range (width d.five).val).map (paths n)).map fs.observed) ∧
    GuardedFiles fs d base paths p (n+1) os xs
  | _, _, _ => False

theorem guardLinks {fs d base paths p n os xs}
    (files : GuardedFiles fs d base paths p n os xs) :
    FromBase fs d base paths (retained p) n os (xs.map toEdit) := by
  induction xs generalizing n os with
  | nil => cases os <;> simp_all [GuardedFiles,FromBase]
  | cons x xs ih =>
    cases os with
    | nil => simp [GuardedFiles] at files
    | cons o os =>
      rw [GuardedFiles] at files
      obtain ⟨⟨first,i,eq,hx,above,link,effects,names,obs⟩,tail⟩ := files
      refine ⟨⟨first,i,eq,hx,above,?_,effects,names,obs⟩,ih tail⟩
      intro j hj accepted
      have hit := link j hj accepted
      rw [probeSpec,Result.ok.injEq] at hit
      exact of_decide_eq_true hit

theorem guardRestart {diff head s os rs} {d : Storage} (writer : Writer diff head s os)
    (run : writeEdits d 0 os (entries s) = some rs)
    (live : SurvivingEdits d 0 os (entries s))
    {g : Replication.Group Summary (summary d.crc s)} (manifest : Concrete g)
    (fresh : Word) (inc : head.val < fresh.val) (next : Buffer)
    (limit : next.val.length ≤ vecLimit) (dest : Storage) {base : Paths}
    (history : Generations dest.five base (entries s)) :
    ∃ p t xs, readPrior manifest head d rs = ok (some p) ∧
      advance diff s next = ok (some t) ∧
      typedStage diff p.headers p.blocks p.current next = ok (some xs) ∧
      let targets := origins fresh (entries s) os (entries t)
      ∀ fs paths rows,
        replica.emit_edits source (editSink (guardedStep dest fresh p (rs.map Part.origin)))
          xs [] = ok (.Ok (),rows) →
        GuardedFiles fs dest base paths p 0 targets xs →
        2 * fs.bad.length < (width dest.five).val →
        StagedPlan dest.five (fullPlan dest.crc t targets) →
        ∃ (group : Replication.Group Manifest (fullPlan dest.crc t targets)) (v : Concrete group),
          v.five = dest.five ∧ readFull v fresh diff dest = ok (some (raw t.current.val)) := by
  obtain ⟨p,read,headers,blocks,current⟩ := readPriorSpec writer run live manifest
  obtain ⟨t,xs,adv,stage,items⟩ := writerSource writer p.headers p.blocks next headers blocks
  refine ⟨p,t,xs,read,adv,by rw [current,stage],?_⟩
  intro targets fs paths rows emit files budget pub
  have previous : retained p = entries s := by
    rw [retained,zipValues,headers,blocks,ReplicationUnits.combine]
  have step := Writer.step writer fresh inc next limit adv
  have links := guardLinks files
  rw [previous,items] at links
  rw [guardedStepSpec,previous,(writeShape run).2,emitEdits,
    positionSequence dest fresh (entries s) os (writerInvariant writer).2.1.symm
      xs [] targets (by simp [targets,items]),← emitEdits] at emit
  exact generationRestart history step ((emittedEdits step dest xs items rows).mp emit)
    links budget pub

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
