import ReplicaDirectoryWalk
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

-- A crash or failed sync may leave every candidate possible. A successful
-- flush fixes the visible parent even if the subsequent listing fails.
inductive Reopens (initial : List (Option Nat)) : List (Option Nat) → Prop where
  | begin : Reopens initial initial
  | interrupted {xs} (prior : Reopens initial xs) : Reopens initial xs
  | failed {xs ys p} (prior : Reopens initial xs) (remaining : List.Sublist ys xs)
      (visible : p ∈ ys) : Reopens initial ys
  | flushed {xs p} (prior : Reopens initial xs) (visible : p ∈ xs) :
      Reopens initial [p]

namespace Reopens
variable {initial xs : List (Option Nat)} {p : Option Nat}

theorem subset (h : Reopens initial xs) : xs ⊆ initial := by
  induction h with
  | begin => exact List.Subset.refl _
  | interrupted _ ih => exact ih
  | failed _ remaining _ ih => exact fun _ m => ih (remaining.subset m)
  | flushed _ seen ih => simpa using ih seen

theorem nonempty (h : Reopens initial xs) (hne : initial ≠ []) : xs ≠ [] := by
  induction h with
  | begin => exact hne
  | interrupted _ ih => exact ih
  | failed _ _ seen _ => intro bad; simp [bad] at seen
  | flushed => simp

theorem stable (h : Reopens [p] xs) : xs = [p] := by
  induction h with
  | begin => rfl
  | interrupted _ ih => exact ih
  | @failed before after x _ remaining seen ih =>
    rw [ih] at remaining
    have len := remaining.length_le
    cases after with
    | nil => simp at seen
    | cons y ys =>
      have eq : y = p := List.mem_singleton.mp (remaining.subset List.mem_cons_self)
      simp at len
      rw [eq,len]
  | flushed _ seen ih =>
    rw [ih,List.mem_singleton] at seen
    rw [seen]

theorem recorded {other good t new five r saved parents}
    (pub : replica.publish (jointRecorder other good t new) (none,[none]) five =
      ok (r,saved,parents)) (h : Reopens parents xs) :
    xs ≠ [] ∧ ∀ p ∈ xs, p ∈ parentChoices new r := by
  have eq := (jointProjection pub).2.1
  refine ⟨h.nonempty (by rw [eq]; cases r <;> simp [parentChoices]),?_⟩
  rw [← eq]
  exact fun _ seen => h.subset seen


open ReplicaDecimal

theorem retryRead {ys : List (Option Nat)} {q : Option Nat} {s : WholeState} {w phase side last attrs decode}
    (prior : Reopens initial xs) (seen : p ∈ xs)
    (later : Reopens [p] ys) (again : q ∈ ys)
    (safe : SafeOpen s.entries s.disk s.base s.current.2.1 s.digest w phase side last attrs decode)
    {tails out rest more listing}
    (partialScan : DirectoryWalk (baseline s.entries tails) out rest)
    (completeScan : DirectoryWalk (baseline s.entries more) listing [])
    (o : Observation s.disk s.base s.current.2.1) :
    let v := MigrationCTL.version w side
    p ∈ initial ∧ q = p ∧ (out ++ rest).Perm (baseline s.entries tails) ∧
    replica.try_newest decimalProducer ⟨out ++ [(none,false)],none,∅⟩ = ok (.Err 0) ∧
    decodeWhole listing o.rows s.digest decode v.number = ok (some (attrs side,v)) ∧
    v.value.Valid ∧ Above v last ∧ AG engine (w,phase,recovered side) (guarantee engine last) := by
  rw [later.stable,List.mem_singleton] at again
  exact ⟨prior.subset seen,again,partialScan.account,(partialScan.interrupted []).2,
    DirectoryWalk.recovered (s := s) safe completeScan o⟩

end Reopens

open ReplicaDecimal
theorem reopenedRead {k start first xs s w c q last m n}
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
      ∀ candidates, Reopens (parentChoices newId r) candidates →
      candidates ≠ [] ∧ ∀ parent ∈ candidates, ∀ (removed : Bool),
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
  have result := plannedRead (n := n) h valid fits junk fault tails order body attempt base limit other reply newId
  intro initial
  rcases result with exhausted | ⟨dest,pre,plan,num,named,tr,r,disk,latch,enc,run,parents,read⟩
  · exact .inl exhausted
  refine .inr ⟨dest,pre,plan,num,named,tr,r,disk,latch,enc,run,?_⟩
  intro candidates attempts
  exact ⟨attempts.nonempty parents,fun parent seen => read parent (attempts.subset seen)⟩

end
end PersistCollectionsProofKernel.Maintenance.Allocator.Mutation.Recursive.ReplicaSeal
