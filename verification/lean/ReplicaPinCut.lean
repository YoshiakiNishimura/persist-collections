import ReplicaRelease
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

def afterPins (s t : Backed diff) (old : DirKey) (actual : Option DirKey) (extra : Pins) : Pins :=
  ⟨diff,t⟩ :: (if canRelease s.world t.world old actual then extra else ⟨diff,s⟩ :: extra)

theorem extraHeld (s t : Backed diff) (old : DirKey) (actual : Option DirKey)
    (extra : Pins) {p} (held : p ∈ extra) : p ∈ afterPins s t old actual extra := by
  unfold afterPins
  split <;> simp [held]

theorem reusableIff (s t : Backed diff) (old : DirKey) (actual : Option DirKey)
    (extra : Pins) {k} (was : k ∈ footprint s.image) :
    available (afterPins s t old actual extra) k = true ↔
      canRelease s.world t.world old actual = true ∧
      k ∉ footprint t.image ∧ available extra k = true := by
  unfold afterPins
  split <;> simp_all [available,protectedIds]

theorem retireAndReuse {s t : Backed diff} {q : Request s.world} {result tag old active a actual z}
    (hit : observed q (some (result,tag)) t.world)
    (step : ExtendsDisk s t) (trace : Detach old active a actual z)
    (extra : Pins) (changes : List Change) (n : Nat) :
    let pins := afterPins s t old actual extra
    let disk := (changes.take n).foldl (recycle pins) t.image.base.bytes
    z.view active = a.view active ∧
    Agrees t.image disk ∧
    (actual ≠ some old ∨ result ≠ .Published ∨ q.removed ≠ true → Agrees s.image disk) ∧
    (∀ p ∈ extra, Agrees p.2.image t.image.base.bytes → Agrees p.2.image disk) ∧
    ∃ u : Backed diff, u.world = t.world ∧ u.image.base.bytes = disk ∧
      footprint u.image = footprint t.image ∧ SafeFrom t.world u.world := by
  intro pins disk
  obtain ⟨test,frame,_⟩ := releaseSpec hit trace
  have activeHeld : Sigma.mk diff t ∈ pins := List.mem_cons_self
  obtain ⟨u,eq,bytes,ids,safe,_⟩ := recoverPrefix pins t.image.base.bytes changes n t
    activeHeld (fun _ _ => rfl)
  refine ⟨frame,?_,?_,?_,u,eq,bytes,ids,safe⟩
  · exact fun k hk => pinnedStable pins _ (changes.take n) activeHeld k hk
  · intro blocked k hk
    have keep : canRelease s.world t.world old actual ≠ true := by
      intro yes
      obtain ⟨h,r,m⟩ := test.mp yes
      exact blocked.elim (· h) (fun e => e.elim (· r) (· m))
    have held : Sigma.mk diff s ∈ pins := by simp [pins,afterPins,keep]
    exact (pinnedStable pins _ (changes.take n) held k hk).trans (step.1.agrees k hk)
  · intro p held agree k hk
    exact (pinnedStable pins _ (changes.take n) (extraHeld s t old actual extra held) k hk).trans
      (agree k hk)

theorem reuseAfterRequest (s : Backed diff) (q : Input s) :
    ∃ event t, observed q.toRequest event t.world ∧ SafeFrom s.world t.world ∧
      ∀ result tag, event = some (result,tag) →
      ∀ old active a actual z, Detach old active a actual z →
      ∀ extra changes n,
        let pins := afterPins s t old actual extra
        let disk := (List.take n changes).foldl (recycle pins) t.image.base.bytes
        ∃ u : Backed diff, u.world = t.world ∧ u.image.base.bytes = disk ∧
          SafeFrom s.world u.world ∧
          (actual ≠ some old ∨ result ≠ .Published ∨ q.removed ≠ true → Agrees s.image disk) := by
  obtain ⟨event,t,hit,step,path⟩ := physicalStep s q
  refine ⟨event,t,hit,concatenate path .refl,?_⟩
  intro result tag eq old active a actual z trace extra changes n pins disk
  subst event
  obtain ⟨_,_,keep,_,u,same,bytes,_,safe⟩ :=
    retireAndReuse hit step trace extra changes n
  exact ⟨u,same,bytes,concatenate path safe.1,keep⟩

end Reopened
end HeldRoot
end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
