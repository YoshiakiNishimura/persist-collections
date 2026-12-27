import ReplicaTotalPublish
import ReplicaLatchStep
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
open MigrationCTL.Phase
open ReplicaDecimal


theorem plannedRead {k start first xs s w c q last m n}
    (h : EncodedTrace k start first xs s w c q last m)
    (valid : start.Valid) (fits : start.Fits)
    (junk : Nat → Item) (fault : Nat → ReplicaSize.Row)
    (tails : List String) {listing : List RawEntry} (order : listing.Perm (baseline s.entries tails))
    (body : Buffer) (attempt : Nat → Attempt) (base : Nat) (limit : Std.Usize)
    (other : replica.Barrier → Bool) (reply : replica.Reply) (newId : Nat) :
    let initial := readSample s (checkedInvariant valid fits (h.fold valid fits).checked).2 junk fault
    (s.number = U64.max ∧ planAfterOpen listing initial.rows s.digest .whole = ok none ∧
      EncodedTrace k start first (false::xs) s w c q last m ∧
      SafeOpen s.entries s.disk s.base s.current.2.1 s.digest w pinned .source last
        (fun _ => m) k.decode) ∨
    ∃ dest pre, planAfterOpen listing initial.rows s.digest .whole = ok (some (dest,pre)) ∧
      dest.1.val = s.number+1 ∧ raw pre.val = ReplicaName.name dest ∧
    ∃ trailer r disk latch, replica.seal_trailer pairAdapter s.digest pre body = ok trailer ∧
      replica.publish (guarded (diskReplies pre body (Array.to_slice trailer) attempt base
        (checkedStage pre.len body.len limit other) reply)) ⟨s.disk,.Clear⟩ dest.2.1 =
          ok (r,⟨disk,latch⟩) ∧
      parentChoices newId r ≠ [] ∧
      ∀ parent ∈ parentChoices newId r, ∀ (removed : Bool),
      (parent = some newId → k.encode ⟨s.number+1,n,w.dst.media⟩ = some body) →
    let keep := decide (parent = some newId)
    let side := chosen (bootPhase r) keep
    ∃ a : WholeRound s, a.disk = disk ∧ a.body = body ∧ a.advanced = keep ∧
      a.outcome = r ∧ a.Checked ∧ a.parent = parent ∧ a.removed = removed ∧
      a.finish.number = start.number + (keep::xs).count true ∧ a.finish.Fits ∧
      Above (MigrationCTL.version w side) (MigrationCTL.version first .source) ∧
      SafeOpen a.finish.entries a.finish.disk a.finish.base a.finish.current.2.1 a.finish.digest
        w (bootPhase r) side (publicationAck w last r) (selectedAttrs m n) k.decode ∧
      a.finish.Valid ∧
      ∀ u, MigrationCTL.pins w side u → ∀ fresh,
        EncodedTrace k start first (keep::xs) a.finish u
          (AdaptiveReplication.resume c q (recovered side)) fresh
          (publicationAck w last r) (if keep then n else m) := by
  intro initial
  have inv := h.fold valid fits
  have head := (traceInvariant valid (checkedInvariant valid fits inv.checked).1).1
  rcases wholePlanSpec head initial tails order .whole with ⟨maxed,stop⟩ | ⟨dest,pre,plan,_,num,_,named,_⟩
  · have blocked := (cacheBlocked (WholeHead.hist head)).mpr (.inr maxed)
    refine .inl ⟨maxed,stop,.exhausted h blocked,?_⟩
    intro tails entries perm later
    have opened := WholeHead.opened head later tails perm
    exact selectedWholeCTLAt s.number inv.path false opened (fun _ => m) k.decode
      (by simpa [SourceCodec,chosen,Replication.visible,bundle,MigrationCTL.store] using inv.source)
      (by simp [chosen,Replication.visible,bundle,WholeHead.number head])
  · obtain ⟨tr,r,disk,latch,enc,run,parents,read⟩ :=
      totalRead (n := n) h valid fits initial tails order plan body attempt base limit other reply newId
    refine .inr ⟨dest,pre,plan,num,named,tr,r,disk,latch,enc,run,parents,?_⟩
    intro parent seen removed encoded keep side
    obtain ⟨a,d,b,adv,out,check,pa,rm,count,bound,floor,safe⟩ := read parent seen removed encoded
    refine ⟨a,d,b,adv,out,check,pa,rm,count,bound,floor,safe,(a.preserve head).1,?_⟩
    intro u pin fresh
    have written : Written k a w n := by
      intro yes
      rw [b]
      exact encoded (of_decide_eq_true (adv.symm.trans yes))
    have agree : chosen (bootPhase a.outcome) a.advanced = side := by rw [out,adv]
    have next := EncodedTrace.step h a check n written u (by rw [agree]; exact pin) fresh
    rw [agree,adv,out] at next
    exact next

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
