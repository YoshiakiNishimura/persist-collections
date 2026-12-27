import ReplicaCodecCuts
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
open RecoveryCTL

structure World (diff : Bool) where
  generations : List Gen
  round : NamedRound
  last : Nat
  history : CrashRounds diff generations round last

variable {diff : Bool}

def version (w : World diff) : Version Payload :=
  ⟨w.round.head.val,raw w.round.bytes.val⟩

def protocol (w : World diff) : Protocol Unit Payload where
  phases := {()}
  advance _ := none
  outcomes _ := [(version w).value]
  good _ bytes := w.last ≤ w.round.head.val ∧
    (∀ slots, readNamedFull w.round.files slots w.round.vote w.round.head diff w.round.store =
      ok (some bytes)) ∧
    ∀ tails listing probes, DirectoryWalk (dirents w.generations tails) listing [] →
      List.Forall₂ MatchesDirent probes listing →
      replica.try_newest decimalProducer ⟨(probes.filter keepProbe).map normalizeProbe,none,∅⟩ =
        ok (.Ok (some (roundGen diff w.round)))

theorem sound (w : World diff) : Sound (protocol w) := by
  constructor
  · intro p; exact ⟨_,List.mem_singleton_self _⟩
  · intro p v member
    have eq : v = (version w).value := List.mem_singleton.mp member
    subst v
    have inv := crashInvariant w.history
    exact ⟨inv.2.2.2,fun slots => (historyRead inv.1 slots).1,
      fun _ _ _ walk metadata => (crashRead w.history (fun _ => w.round.vote.slots)
        walk metadata).2.1⟩

def machine (diff : Bool) : Engine (World diff) Unit Payload Payload where
  protocol := protocol
  start := ()
  bound w _ := version w
  result w bytes := ⟨w.round.head.val,bytes⟩
  resume w n u := n.2 = recovered (version w).value ∧
    w.last ≤ u.last ∧ (u.round = w.round ∨ CompletedRound diff w.round u.round)
  confirmed _ := False
  sound := sound
  entry _ := Finset.mem_singleton_self _
  advance _ _ _ h := by cases h
  read w _ v h := ⟨le_rfl,fun _ => List.mem_singleton.mp h⟩
  handoff w _ u _ h := by
    rcases h.2.2 with eq|done
    · simp only [version,eq]; exact RepeatedRecoveryCTL.same _
    · cases done with
      | finish _ _ _ inc _ _ _ _ _ _ _ _ _ _ =>
        exact ⟨inc.le,fun eq => False.elim (Nat.ne_of_lt inc eq)⟩

theorem always (w : World diff) :
    AG (machine diff) (w,(),recovered (version w).value)
      (guarantee (machine diff) (version w)) := by
  refine RepeatedRecoveryCTL.global (machine diff) (x := (w,(),recovered (version w).value)) ?_ (RepeatedRecoveryCTL.same (version w))
  exact (RecoveryCTL.member (protocol w) () (recovered (version w).value)).mpr
    ⟨Finset.mem_singleton_self _,List.mem_singleton_self _⟩

theorem nextRead (w u : World diff) (floor : w.last ≤ u.last)
    (edge : u.round = w.round ∨ CompletedRound diff w.round u.round) :
    Reach (machine diff) (w,(),recovered (version w).value)
      (u,(),recovered (version u).value) ∧ Above (version u) (version w) := by
  have insideW : inside (machine diff) (w,(),recovered (version w).value) :=
    (RecoveryCTL.member (protocol w) () (recovered (version w).value)).mpr
      ⟨Finset.mem_singleton_self _,List.mem_singleton_self _⟩
  have start : Reach (machine diff) (w,(),recovered (version w).value) (u,(),running) :=
    .more .refl (.update insideW ⟨rfl,floor,edge⟩)
  have hit : Reach (machine diff) (w,(),recovered (version w).value) (u,(),crashed) := by
    apply Reach.more start
    apply Step.localEdge
    exact crashAt (protocol u) () running (inductionBound _ insideW start).1
  have read : Reach (machine diff) (w,(),recovered (version w).value)
      (u,(),recovered (version u).value) :=
    .more hit (.localEdge ((coverage (protocol u) () (Finset.mem_singleton_self _) _).mpr
      (List.mem_singleton_self _)))
  exact ⟨read,(inductionBound _ insideW read).2⟩

theorem floors {x y : Point (World diff) Unit Payload}
    (path : Reach (machine diff) x y) : x.1.last ≤ y.1.last := by
  induction path with
  | refl => exact le_rfl
  | more _ edge ih =>
    cases edge with
    | localEdge => exact ih
    | update _ h => exact le_trans ih h.2.1

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
