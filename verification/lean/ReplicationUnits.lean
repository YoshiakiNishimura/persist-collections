import Replication

namespace PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.TypedGraph.ReplicationUnits
open PersistCollections PersistCollections.BPlusTree.Cow
open RepeatedRecoveryCTL RecoveryCTL.Mode
open Replication (Group Bundle)
open scoped Classical
noncomputable section
abbrev Data := Physical.Bytes

/-- Split off the longest common prefix. Running this on the reversed
    remaining tails finds a non-overlapping common suffix. -/
def common : Data → Data → Data × Data × Data
  | x::xs, y::ys =>
    if x = y then
      let t := common xs ys
      (x::t.1,t.2)
    else ([],x::xs,y::ys)
  | xs,ys => ([],xs,ys)

theorem splitCommon (x y : Data) :
    let t := common x y
    t.1 ++ t.2.1 = x ∧ t.1 ++ t.2.2 = y := by
  induction x generalizing y with
  | nil => simp [common]
  | cons a xs ih =>
    cases y with
    | nil => simp [common]
    | cons b ys =>
      by_cases eq : a=b
      · subst b
        simpa [common] using ih ys
      · simp [common,eq]

structure Edit where
  left : Nat
  right : Nat
  body : Data

def change (x y : Data) : Edit :=
  let t := common x y
  let s := common t.2.1.reverse t.2.2.reverse
  ⟨t.1.length,s.1.length,s.2.2.reverse⟩

def splice (x : Data) (e : Edit) :=
  x.take e.left ++ e.body ++ x.drop (x.length-e.right)

theorem spliceChange (x y : Data) : splice x (change x y) = y := by
  have h := splitCommon x y
  unfold change
  generalize common x y = t at h ⊢
  obtain ⟨l,a,b⟩ := t
  have k := splitCommon a.reverse b.reverse
  dsimp at h ⊢
  generalize common a.reverse b.reverse = s at k ⊢
  obtain ⟨r,u,v⟩ := s
  dsimp at k ⊢
  have ha := congrArg List.reverse k.1
  have hb := congrArg List.reverse k.2
  simp at ha hb
  rw [← h.1,← h.2,← ha,← hb]
  simp [splice,List.append_assoc]
  rw [← Nat.add_assoc, Nat.add_sub_cancel, ← List.append_assoc]
  simp

def pages : Data → List Data
  | [] => []
  | x::xs => (x::xs).take 4096 :: pages ((x::xs).drop 4096)
termination_by xs => xs.length
decreasing_by simp

theorem pageJoin (xs : Data) : (pages xs).flatten = xs := by
  induction xs using pages.induct with
  | case1 => simp [pages]
  | case2 x xs ih => rw [pages,List.flatten_cons,ih,List.take_append_drop]

/-- A previously published slot may be linked at the same position only
    when its complete tagged frame matches. Otherwise write a fresh copy. -/
def stageSlot (expected : Data) (old : Option Data) : Data :=
  match old with
  | some existing => if existing = expected then existing else expected
  | none => expected

theorem verifiedReuse (expected : Data) (old : List (Option Data)) :
    old.map (stageSlot expected) = List.replicate old.length expected := by
  induction old with
  | nil => simp
  | cons x rest ih =>
    rw [List.map_cons,ih,List.length_cons,List.replicate_succ]
    cases x <;> simp [stageSlot]

def edits : Data → List Data → List Edit
  | _, [] => []
  | x, y::ys => change x y :: edits y ys

theorem logReplay (x y : Data) (middle : List Data) :
    (edits x (middle ++ [y])).foldl splice x = y := by
  induction middle generalizing x with
  | nil => simp [edits,spliceChange]
  | cons z zs ih => simp [edits,spliceChange,ih]


inductive Strategy where
  | whole
  | page
  | log (base : Data) (middle : List Data)
  | differential (base : Data)

def literal (b : Data) : Edit := ⟨0,0,b⟩

def plan (s : Strategy) (out : Data) : List Edit :=
  match s with
  | .whole => [literal out]
  | .page => (pages out).map literal
  | .log base middle => literal base :: edits base (middle ++ [out])
  | .differential base => [literal base,change base out]

def rebuild (s : Strategy) (parts : List Edit) : Data :=
  match s with
  | .page => (parts.map Edit.body).flatten
  | _ => parts.foldl splice []

theorem roundtrip (s : Strategy) (out : Data) : rebuild s (plan s out) = out := by
  have init (x : Data) : splice [] (literal x) = x := by simp [splice,literal]
  cases s with
  | whole => simp [plan,rebuild,init]
  | page => simpa [plan,rebuild,List.map_map,literal,Function.comp_def] using pageJoin out
  | log base mid => simp only [plan,rebuild,List.foldl_cons,init,logReplay]
  | differential base => simp [plan,rebuild,init,spliceChange]

/-- An edit's two slice boundaries come from the voted manifest. Each
    body vote uses the validated origin generation and position of its
    entry. Different positions may have different missing slots. -/
def header (e : Edit) := (e.left,e.right)

inductive Votes : List Edit → Type where
  | nil : Votes []
  | cons {e : Edit} {es : List Edit} (body : Group Data e.body) (rest : Votes es) : Votes (e::es)

def collect {es} : Votes es → Option (List Data)
  | .nil => some []
  | .cons body rest => do
    let b ← Replication.read body
    return b :: (← collect rest)

theorem collect_ok {es} (v : Votes es) : collect v = some (es.map Edit.body) := by
  induction v with
  | nil => rfl
  | cons body rest ih => simp [collect,Replication.whole,ih]

def join (h : Nat × Nat) (b : Data) : Edit := ⟨h.1,h.2,b⟩

theorem combine (es : List Edit) :
    List.zipWith join (es.map header) (es.map Edit.body) = es := by
  induction es with
  | nil => rfl
  | cons e rest ih => simp only [List.map_cons,List.zipWith_cons_cons,ih]; rfl

structure Image (s : Strategy) (bytes : Data) where
  manifest : Group (List (Nat × Nat)) ((plan s bytes).map header)
  bodies : Votes (plan s bytes)

def load {s bytes} (img : Image s bytes) : Option Data := do
  let hs ← Replication.read img.manifest
  let bs ← collect img.bodies
  return rebuild s (List.zipWith join hs bs)

theorem load_ok {s bytes} (img : Image s bytes) : load img = some bytes := by
  simp only [load,Replication.whole,collect_ok,Option.bind_eq_bind,Option.bind_some,combine,roundtrip]
  rfl

theorem switch {s t bytes} (old : Image s bytes) (fresh : Image t bytes) :
    load old = load fresh := by rw [load_ok,load_ok]


open MigrationCTL (Window Phase Side)
open Replication (bundle chosen visible latest)

/-- Only the layout of the selected generation is required. Neither
    repair nor replay reads a previous generation directory. -/
structure Packed (s : Strategy) (expected : Bundle) where
  bytes : Data
  image : Image s bytes
  decode : Data → Option Bundle
  codec : decode bytes = some expected

def readHead {s b} (n : Nat) (debris : List Nat) (g : Packed s b)
    (rev : Nat) : Option (Data × Version State) := do
  let raw ← load g.image
  let value ← g.decode raw
  if value.generation = latest n debris then
    return (value.metadata,⟨rev,← MigrationCTL.decode value.media⟩)
  else none

theorem recovery {w : Window} {p : Phase} {floor}
    (tr : Trace MigrationCTL.engine (w,p,running) floor)
    (kept : Bool) (n : Nat) (debris : List Nat) (old : ∀ m ∈ debris, m ≤ n)
    (attrs : Side → Data) (strategy : Strategy)
    (g : Packed strategy (bundle w n attrs (chosen p kept))) :
    let side := chosen p kept
    let head := if visible p kept then n+1 else n
    let v := MigrationCTL.version w side
    readHead head debris g v.number = some (attrs side,v) ∧
    v.value.Valid ∧ Above v floor ∧
    StrategyWrites.Safe MigrationCTL.engine w p side floor := by
  intro side head v
  have good := StrategyWrites.bridge MigrationCTL.engine tr side (Replication.allowed p kept)
  have bound : ∀ m ∈ debris, m ≤ head := by
    intro m hm
    have := old m hm
    unfold head; split <;> omega
  have matchHead : (bundle w n attrs side).generation = head := by
    unfold side head chosen; split <;> simp [bundle]
  have dec : MigrationCTL.decode (bundle w n attrs side).media = some v.value := good.2.1.1
  refine ⟨?_,good.2.1.2.1,good.2.2.1,good⟩
  unfold readHead
  rw [load_ok,Replication.latest_eq head debris bound]
  simp only [Option.bind_eq_bind, Option.bind_some,g.codec]
  change (if (bundle w n attrs side).generation = head then
      (do return ((bundle w n attrs side).metadata,Version.mk v.number (← MigrationCTL.decode (bundle w n attrs side).media)))
    else none) = some (attrs side,v)
  simp [matchHead,dec]
  rfl

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.Adaptive.TypedGraph.ReplicationUnits
