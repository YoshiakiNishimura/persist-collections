import SessionLookup

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.PointGet
open Aeneas Aeneas.Std Result
open PersistCollections PersistCollections.BPlusTree PersistCollections.BPlusTree.Cow
open PersistCollectionsProofKernel.SessionCache

structure Pool (p b : Nat) where
  keys : List Nat
  charges : Charges
  valid : aligned keys charges
  bound : bounded p b (sizes charges keys)

variable {p b : Nat} {S L B R E : Type}

def Pool.offer (c : Pool p b) (a q : Nat) : Pool p b :=
  if h : c.charges a = none ∧ 0 < p ∧ q ≤ b then
    let k := evictions p b q (sizes c.charges c.keys)
    let proof := missBound p b c.keys c.charges c.valid a q h.1 c.bound h.2.1 h.2.2
    ⟨c.keys.drop k ++ [a], fun i => if i = a then some q else trim k c.keys c.charges i,
      proof.1, by
        constructor
        · simpa only [k,sizes,List.length_map] using proof.2.1
        · exact proof.2.2⟩
  else c

structure Tracked (S : Type) (p b : Nat) where
  base : S
  pool : Pool p b
  hits : Std.U64
  misses : Std.U64

structure Policy (L B R : Type) (p b : Nat) where
  address : L → Nat
  charge : L → LookupPage B R → Option Nat

variable (ops : PointRead S L B R String E) (policy : Policy L B R p b)

def updatePool (c : Pool p b) (l : L) (out : core.result.Result (LookupPage B R) E) :=
  match out with
  | .Err _ => c
  | .Ok page =>
    match policy.charge l page with
    | none => c
    | some q => c.offer (policy.address l) q

def tracked : PointRead (Tracked S p b) L B R String E where
  FencesInst := ops.FencesInst
  LeafKeysInst := ops.LeafKeysInst
  below s := ops.below s.base
  child := ops.child
  value := ops.value
  read s l :=
    cache_probe s.hits s.misses (s.pool.charges (policy.address l)).isSome >>= fun counts =>
      ops.read s.base l >>= fun result =>
        ok (result.1,⟨result.2,updatePool policy s.pool l result.1,counts.1,counts.2⟩)

def meter : Meter (tracked ops policy) where
  hits s := s.hits
  misses s := s.misses
  address := policy.address
  keys s := s.pool.keys
  charges s := s.pool.charges
  valid s := s.pool.valid
  tick := by
    intro s l page t read
    obtain ⟨a,b,e,_,_⟩ := probeSpec
      ⟨policy.address l,s.pool.keys,s.pool.charges,s.pool.valid,false⟩ s.hits s.misses
    simp only [resident] at e
    simp [tracked,e] at read
    cases eq : ops.read s.base l with
    | ret pair =>
      rw [eq] at read
      simp at read
      rw [← read.2,e]
    | _ => rw [eq] at read; simp at read

theorem liftRead {s : Tracked S p b} (read : ops.read s.base l = ok (page,t)) :
    ∃ u, (tracked ops policy).read s l = ok (page,u) ∧ u.base = t ∧
      u.pool = updatePool policy s.pool l page := by
  obtain ⟨a,b,e,_,_⟩ := probeSpec
    ⟨policy.address l,s.pool.keys,s.pool.charges,s.pool.valid,false⟩ s.hits s.misses
  simp only [resident] at e
  exact ⟨⟨t,updatePool policy s.pool l page,a,b⟩,by simp [tracked,e,read],rfl,rfl⟩

theorem liftLayout {s : Tracked S p b} {key depth : Nat} {l : L} {page : Page}
    (layout : Layout ops key depth s.base l page) :
    Layout (tracked ops policy) key depth s l page := by
  induction depth generalizing s l page with
  | zero => contradiction
  | succ d ih =>
    cases page with
    | leaf rows =>
      obtain ⟨data,n,t,read,input,value⟩ := layout
      obtain ⟨u,e,_,_⟩ := liftRead ops policy (s := s) read
      exact ⟨data,n,u,e,input,value⟩
    | branch children =>
      obtain ⟨data,n,t,cs,read,input,keys,access⟩ := layout
      obtain ⟨u,e,base,_⟩ := liftRead ops policy (s := s) read
      refine ⟨data,n,u,cs,e,input,keys,?_⟩
      intro i bound
      obtain ⟨next,child,sub⟩ := access i bound
      exact ⟨next,child,ih (s := u) (by rw [base]; exact sub)⟩

theorem trackedGet {s : Tracked S p b} {tree : Root} {key : Nat}
    (layout : RootLayout ops key s.base root tree) (valid : tree.Exact) :
    ∃ answer t ps, point_get (tracked ops policy) s root = ok (.Ok answer,t) ∧
      Correct key tree.rows answer ∧ Counts (meter ops policy) s t ps ∧
      (attempted ps).length ≤ tree.depth := by
  apply countedGet _ _ valid
  unfold RootLayout at *
  obtain ⟨d,link⟩ := tree
  cases root <;> cases link <;> simp_all only
  exact ⟨layout.1,liftLayout ops policy (s := s) layout.2⟩

theorem liftFault {s : Tracked S p b} (fault : Fault ops l s.base e t) :
    ∃ u, Fault (tracked ops policy) l s e u ∧ u.base = t := by
  generalize he : s.base = start at fault
  induction fault generalizing s with
  | here read =>
    rw [← he] at read
    obtain ⟨u,step,base,_⟩ := liftRead ops policy (s := s) read
    exact ⟨u,.here step,base⟩
  | down read route access _ ih =>
    rw [← he] at read
    obtain ⟨mid,step,base,_⟩ := liftRead ops policy (s := s) read
    obtain ⟨u,sub,final⟩ := ih base
    exact ⟨u,.down step route access sub,final⟩

theorem failedRead {s : Tracked S p b} (read : ops.read s.base l = ok (.Err e,t)) :
    ∃ u, (tracked ops policy).read s l = ok (.Err e,u) ∧ u.base = t ∧ u.pool = s.pool :=
  liftRead ops policy (s := s) read

theorem residentRead {c : Pool p b} {l : L}
    (hit : c.charges (policy.address l) ≠ none)
    (page : core.result.Result (LookupPage B R) E) :
    updatePool policy c l page = c := by
  cases page with
  | Err => rfl
  | Ok value =>
    unfold updatePool
    cases eq : policy.charge l value <;> simp [Pool.offer,hit,eq]

end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.PointGet
